import GuideData
namespace Replay8.Guide.Data
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem ok12 : passes catalog seg12 = true := by decide +kernel
#print axioms ok12
theorem ok13 : passes catalog seg13 = true := by decide +kernel
#print axioms ok13
theorem ok14 : passes catalog seg14 = true := by decide +kernel
#print axioms ok14
theorem ok15 : passes catalog seg15 = true := by decide +kernel
#print axioms ok15
end Replay8.Guide.Data
