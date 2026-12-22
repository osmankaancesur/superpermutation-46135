import ProjectionWords
import BlueprintData
namespace CoverToChains.Concrete.Replay.Projected
open S8Blue.Data Replay8.Projection
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem gap200 : Replay8.Projection.forest codes (((branch200 ++ branch201) ++ (branch202 ++ branch203)) ++ ((branch204 ++ branch205) ++ (branch206 ++ branch207))) = true := by native_decide
#print axioms gap200
end CoverToChains.Concrete.Replay.Projected
