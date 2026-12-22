import GuideData
namespace Replay8.Guide.Data
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem ok30 : passes catalog seg30 = true := by decide +kernel
#print axioms ok30
end Replay8.Guide.Data
