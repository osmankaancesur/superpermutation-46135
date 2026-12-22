import ProjectionWords
import BlueprintData
namespace CoverToChains.Concrete.Replay.Projected
open S8Blue.Data Replay8.Projection
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem gap152 : Replay8.Projection.forest codes (((branch152 ++ branch153) ++ (branch154 ++ branch155)) ++ ((branch156 ++ branch157) ++ (branch158 ++ branch159))) = true := by native_decide
#print axioms gap152
end CoverToChains.Concrete.Replay.Projected
