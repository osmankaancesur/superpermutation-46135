import GuideData
namespace Replay8.Guide.Data
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem ok52 : passes catalog seg52 = true := by decide +kernel
#print axioms ok52
end Replay8.Guide.Data
