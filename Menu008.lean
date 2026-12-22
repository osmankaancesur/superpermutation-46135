import GuideData
namespace Replay8.Guide.Data
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem ok8 : passes catalog seg8 = true := by decide +kernel
#print axioms ok8
theorem ok9 : passes catalog seg9 = true := by decide +kernel
#print axioms ok9
theorem ok10 : passes catalog seg10 = true := by decide +kernel
#print axioms ok10
theorem ok11 : passes catalog seg11 = true := by decide +kernel
#print axioms ok11
end Replay8.Guide.Data
