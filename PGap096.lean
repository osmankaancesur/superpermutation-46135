import ProjectionWords
import BlueprintData
namespace CoverToChains.Concrete.Replay.Projected
open S8Blue.Data Replay8.Projection
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem gap96 : Replay8.Projection.forest codes (((branch96 ++ branch97) ++ (branch98 ++ branch99)) ++ ((branch100 ++ branch101) ++ (branch102 ++ branch103))) = true := by native_decide
#print axioms gap96
end CoverToChains.Concrete.Replay.Projected
