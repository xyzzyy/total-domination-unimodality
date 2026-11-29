import SmallOrderCounts

namespace TotalDomination.SmallOrder

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem fastPath_correct (k : ℕ) (hk : k ≤ 12) (a b : Bool) :
    fastPath k a b = pathValue k a b := by
  interval_cases k <;> cases a <;> cases b <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem fastCycle_correct (k : ℕ) (hk : k ≤ 12) :
    fastCycle k = cycleValue k := by
  interval_cases k <;> decide

#print axioms fastPath_correct
#print axioms fastCycle_correct

end TotalDomination.SmallOrder
