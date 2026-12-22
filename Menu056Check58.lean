import GuideData
namespace Replay8.Guide.Data
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem ok58 : passes catalog seg58 = true := by decide +kernel
#print axioms ok58
end Replay8.Guide.Data
