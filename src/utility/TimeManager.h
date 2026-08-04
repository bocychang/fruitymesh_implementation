////////////////////////////////////////////////////////////////////////////////
// /****************************************************************************
// **
// ** Copyright (C) 2015-2022 M-Way Solutions GmbH
// ** Contact: https://www.blureange.io/licensing
// **
// ** This file is part of the Bluerange/FruityMesh implementation
// **
// ** $BR_BEGIN_LICENSE:GPL-EXCEPT$
// ** Commercial License Usage
// ** Licensees holding valid commercial Bluerange licenses may use this file in
// ** accordance with the commercial license agreement provided with the
// ** Software or, alternatively, in accordance with the terms contained in
// ** a written agreement between them and M-Way Solutions GmbH.
// ** For licensing terms and conditions see https://www.bluerange.io/terms-conditions. For further
// ** information use the contact form at https://www.bluerange.io/contact.
// **
// ** GNU General Public License Usage
// ** Alternatively, this file may be used under the terms of the GNU
// ** General Public License version 3 as published by the Free Software
// ** Foundation with exceptions as appearing in the file LICENSE.GPL3-EXCEPT
// ** included in the packaging of this file. Please review the following
// ** information to ensure the GNU General Public License requirements will
// ** be met: https://www.gnu.org/licenses/gpl-3.0.html.
// **
// ** $BR_END_LICENSE$
// **
// ****************************************************************************/
////////////////////////////////////////////////////////////////////////////////
#pragma once

#include "FmTypes.h"
constexpr static u32 ticksPerSecond = 32768; // The amount of ticks it takes for one second to pass. Platform dependent!

// ============================================================================
// BlueSync Algorithm: Linear Drift Model (T_master = slope * T_local + offset)
// Collects timestamp pairs during sync events and estimates clock drift via
// linear regression. This allows predicting remote time without re-syncing.
// ============================================================================
struct DriftEstimation {
    static constexpr u8 MAX_SAMPLES = 8;

    struct TimePair {
        u32 localTicks;   // Local RTC ticks at sync event
        u32 remoteTicks;  // Remote node's ticks from TimeSyncInitial
    };

    TimePair samples[MAX_SAMPLES];
    u8 sampleCount = 0;
    u8 sampleIndex = 0; // circular buffer index

    // Linear regression results (fixed-point: slope is scaled by 1000000)
    i32 slope_ppm = 0;   // drift rate in parts-per-million (0 = no drift)
    i32 offset_ticks = 0; // offset in ticks
    bool driftEstimated = false;

    void AddSample(u32 local, u32 remote)
    {
        samples[sampleIndex] = {local, remote};
        sampleIndex = (sampleIndex + 1) % MAX_SAMPLES;
        if (sampleCount < MAX_SAMPLES) sampleCount++;
    }

    // Simple two-point drift estimation (uses oldest and newest sample)
    // Returns drift in ppm: positive = local clock is faster
    void CalculateDrift()
    {
        if (sampleCount < 2) {
            driftEstimated = false;
            return;
        }

        // Get oldest and newest samples
        u8 oldestIdx = (sampleCount < MAX_SAMPLES) ? 0 : sampleIndex;
        u8 newestIdx = (sampleIndex == 0) ? (MAX_SAMPLES - 1) : (sampleIndex - 1);

        u32 localDelta = samples[newestIdx].localTicks - samples[oldestIdx].localTicks;
        u32 remoteDelta = samples[newestIdx].remoteTicks - samples[oldestIdx].remoteTicks;

        if (localDelta == 0 || remoteDelta == 0) {
            driftEstimated = false;
            return;
        }

        // slope_ppm = ((localDelta - remoteDelta) * 1000000) / remoteDelta
        // Positive means local is faster, negative means local is slower
        int64_t diff = (int64_t)localDelta - (int64_t)remoteDelta;
        slope_ppm = (i32)((diff * 1000000LL) / (int64_t)remoteDelta);

        offset_ticks = (i32)(samples[newestIdx].remoteTicks -
                             samples[newestIdx].localTicks);

        driftEstimated = true;
    }

    void Reset()
    {
        sampleCount = 0;
        sampleIndex = 0;
        slope_ppm = 0;
        offset_ticks = 0;
        driftEstimated = false;
    }
};

class TimePoint {
private:
    u32 unixTime;
    u32 additionalTicks;
public:
    TimePoint(u32 unixTime, u32 additionalTicks);
    TimePoint();

    //The difference between two TimePoints, in ticks 
    i32 operator-(const TimePoint& other);
    TimePoint& operator=(const TimePoint& other) = default;

    u32 GetAdditionalTicks() const;
};

class TimeSyncedListener
{
public:
    TimeSyncedListener() {};
    virtual ~TimeSyncedListener() {};

    virtual void TimeSyncedHandler() = 0;
};


/*
 * The TimeManager is responsible for synchronizing times beetween different
 * nodes in the network.
 */
class TimeManager {
private:
    u32 syncTime = 0; // The sync time is a timestamp that describes since when the time is synced and progragated via the mesh.
                      // Note: This is NOT the timestamp when the node was synced but the mesh!
    u32 timeSinceSyncTime = 0;
    u32 additionalTicks = 0; // Time that was impossible to store in timeSinceSyncTime, because it is too short (less than one 
                             // second). Unit is platform dependent!

    u32 counter = 0; // Gets incremented every time new data is available. Makes sure that we are always able to set the time, even backwards.

    i16 offset = 0; // Time Offset in minutes, can be used for time zones

    bool waitingForCorrection = false;
    bool timeCorrectionReceived = false;
    bool isTimeMaster = false; //This will be set to true if the time was given directly to this node (e.g. via UPDATE_TIMESTAMP or locally)

    TimeSyncedListener* timeSyncedListener = nullptr;

    // BlueSync: Drift Prediction — compensate clock drift between sync events
    static constexpr u32 DRIFT_CORRECTION_INTERVAL_S = 10; // Apply drift correction every 10 seconds
    static constexpr u32 RESYNC_INTERVAL_DS = 600;          // Re-sync connections every 60 seconds (600 ds)
    i32 drift_ppm = 0;                    // Estimated drift in ppm from DriftEstimation
    bool driftCompensationEnabled = false; // Enable after first successful drift estimation
    u32 timeSinceLastDriftCorrection = 0;  // Seconds since last drift correction
    u32 totalDriftCorrectionTicks = 0;     // Accumulated drift correction ticks for logging

public:
    TimeManager();

    //Returns the UTC time in seconds
    //either since the node has started or the absolute unix timestamp if the time was synced
    u32 GetUtcTime();

    //Returns the Local time in seconds (uses the time offset)
    //either since the node has started or the absolute unix timestamp if the time was synced
    u32 GetLocalTime();

    //Returns the offset in minutes between UTC time and local time (time zone)
    i16 GetOffset();

    //Can be used to check if this node was given an absolute time (not synced from other nodes)
    bool IsTimeMaster();

    //Similar to GetLocalTime, but will additionally return the number of extra crystal ticks that can be added to the full seconds
    TimePoint GetLocalTimePoint();

    //Allows to set the time locally on a node so that it is time master and distributes the time
    void SetMasterTime(u32 syncTime, u32 timeSinceSyncTime, i16 offset, u32 additionalTicks = 0);

    //These methods are used to process the received time from the network
    void SetTime(const TimeSyncInitial& timeSyncIntitialMessage);
    void SetTime(const TimeSyncInterNetwork& timeSyncInterNetwork);

    //Checks if the time has ever been synced
    bool IsTimeSynced() const;

    //Checks if the sync has received an additional time correction
    bool IsTimeCorrected() const;

    void AddTicks(u32 ticks);
    void AddCorrection(u32 ticks);

    void ProcessTicks();

    // BlueSync: Drift management methods
    void SetDriftEstimation(i32 ppm);     // Set drift rate from DriftEstimation calculation
    i32  GetDriftPpm() const;             // Get current drift rate
    bool IsDriftCompensationActive() const;
    u32  GetResyncIntervalDs() const;     // Get recommended re-sync interval
    
    void HandleUpdateTimestampMessages(ConnPacketHeader const * packetHeader, MessageLength dataLength);

    //Trivial implementation for converting the timestamp in human readable format
    //This does not pay respect to any leap seconds, gap years, whatever
    static void ConvertTimeToString(u32 time, i16 offset, u32 ticks, char* buffer, u16 bufferSize);

    //This prints the node's time itself
    void ConvertTimeToString(char* buffer, u16 bufferSize);

    TimeSyncInitial GetTimeSyncIntialMessage(NodeId receiver) const;
    TimeSyncInterNetwork GetTimeSyncInterNetworkMessage(NodeId receiver) const;

    void AddTimeSyncedListener(TimeSyncedListener* listener);
};
