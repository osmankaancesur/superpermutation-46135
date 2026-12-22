import ProjectionWords
import BlueprintData
namespace CoverToChains.Concrete.Replay.Projected
open S8Blue.Data Replay8.Projection
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem gap104 : Replay8.Projection.forest codes (((branch104 ++ branch105) ++ (branch106 ++ branch107)) ++ ((branch108 ++ branch109) ++ (branch110 ++ branch111))) = true := by native_decide
#print axioms gap104
end CoverToChains.Concrete.Replay.Projected
