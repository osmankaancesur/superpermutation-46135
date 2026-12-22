import GuideData
namespace Replay8.Guide.Data
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem ok20 : passes catalog seg20 = true := by decide +kernel
#print axioms ok20
theorem ok21 : passes catalog seg21 = true := by decide +kernel
#print axioms ok21
theorem ok22 : passes catalog seg22 = true := by decide +kernel
#print axioms ok22
theorem ok23 : passes catalog seg23 = true := by decide +kernel
#print axioms ok23
end Replay8.Guide.Data
