import ProjectionWords
import BlueprintData
namespace CoverToChains.Concrete.Replay.Projected
open S8Blue.Data Replay8.Projection
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem gap176 : Replay8.Projection.forest codes (((branch176 ++ branch177) ++ (branch178 ++ branch179)) ++ ((branch180 ++ branch181) ++ (branch182 ++ branch183))) = true := by native_decide
#print axioms gap176
end CoverToChains.Concrete.Replay.Projected
