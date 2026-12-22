import GuideData
namespace Replay8.Guide.Data
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem ok59 : passes catalog seg59 = true := by decide +kernel
#print axioms ok59
end Replay8.Guide.Data
