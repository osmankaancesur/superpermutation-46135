import ProjectionWords
import BlueprintData
namespace CoverToChains.Concrete.Replay.Projected
open S8Blue.Data Replay8.Projection
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem gap184 : Replay8.Projection.forest codes (((branch184 ++ branch185) ++ (branch186 ++ branch187)) ++ ((branch188 ++ branch189) ++ (branch190 ++ branch191))) = true := by native_decide
#print axioms gap184
end CoverToChains.Concrete.Replay.Projected
