import ProjectionWords
import BlueprintData
namespace CoverToChains.Concrete.Replay.Projected
open S8Blue.Data Replay8.Projection
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem gap192 : Replay8.Projection.forest codes (((branch192 ++ branch193) ++ (branch194 ++ branch195)) ++ ((branch196 ++ branch197) ++ (branch198 ++ branch199))) = true := by native_decide
#print axioms gap192
end CoverToChains.Concrete.Replay.Projected
