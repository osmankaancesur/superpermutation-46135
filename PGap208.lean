import ProjectionWords
import BlueprintData
namespace CoverToChains.Concrete.Replay.Projected
open S8Blue.Data Replay8.Projection
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem gap208 : Replay8.Projection.forest codes (((branch208 ++ branch209) ++ (branch210 ++ branch211)) ++ ((branch212 ++ branch213) ++ (branch214 ++ branch215))) = true := by native_decide
#print axioms gap208
end CoverToChains.Concrete.Replay.Projected
