import GuideData
namespace Replay8.Guide.Data
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem ok24 : passes catalog seg24 = true := by decide +kernel
#print axioms ok24
end Replay8.Guide.Data
