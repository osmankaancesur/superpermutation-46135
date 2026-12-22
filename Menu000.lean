import GuideData
namespace Replay8.Guide.Data
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem ok0 : passes catalog seg0 = true := by decide +kernel
#print axioms ok0
theorem ok1 : passes catalog seg1 = true := by decide +kernel
#print axioms ok1
theorem ok2 : passes catalog seg2 = true := by decide +kernel
#print axioms ok2
theorem ok3 : passes catalog seg3 = true := by decide +kernel
#print axioms ok3
end Replay8.Guide.Data
