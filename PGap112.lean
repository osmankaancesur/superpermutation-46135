import ProjectionWords
import BlueprintData
namespace CoverToChains.Concrete.Replay.Projected
open S8Blue.Data Replay8.Projection
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem gap112 : Replay8.Projection.forest codes (((branch112 ++ branch113) ++ (branch114 ++ branch115)) ++ ((branch116 ++ branch117) ++ (branch118 ++ branch119))) = true := by native_decide
#print axioms gap112
end CoverToChains.Concrete.Replay.Projected
