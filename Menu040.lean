import GuideData
namespace Replay8.Guide.Data
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem ok40 : passes catalog seg40 = true := by decide +kernel
#print axioms ok40
theorem ok41 : passes catalog seg41 = true := by decide +kernel
#print axioms ok41
theorem ok42 : passes catalog seg42 = true := by decide +kernel
#print axioms ok42
theorem ok43 : passes catalog seg43 = true := by decide +kernel
#print axioms ok43
end Replay8.Guide.Data
