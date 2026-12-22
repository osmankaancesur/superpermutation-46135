import GuideData
namespace Replay8.Guide.Data
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem ok4 : passes catalog seg4 = true := by decide +kernel
#print axioms ok4
theorem ok5 : passes catalog seg5 = true := by decide +kernel
#print axioms ok5
theorem ok6 : passes catalog seg6 = true := by decide +kernel
#print axioms ok6
theorem ok7 : passes catalog seg7 = true := by decide +kernel
#print axioms ok7
end Replay8.Guide.Data
