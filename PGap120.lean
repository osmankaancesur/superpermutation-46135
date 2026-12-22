import ProjectionWords
import BlueprintData
namespace CoverToChains.Concrete.Replay.Projected
open S8Blue.Data Replay8.Projection
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem gap120 : Replay8.Projection.forest codes (((branch120 ++ branch121) ++ (branch122 ++ branch123)) ++ ((branch124 ++ branch125) ++ (branch126 ++ branch127))) = true := by native_decide
#print axioms gap120
end CoverToChains.Concrete.Replay.Projected
