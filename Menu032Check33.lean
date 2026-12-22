import GuideData
namespace Replay8.Guide.Data
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem ok33 : passes catalog seg33 = true := by decide +kernel
#print axioms ok33
end Replay8.Guide.Data
