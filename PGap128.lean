import ProjectionWords
import BlueprintData
namespace CoverToChains.Concrete.Replay.Projected
open S8Blue.Data Replay8.Projection
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem gap128 : Replay8.Projection.forest codes (((branch128 ++ branch129) ++ (branch130 ++ branch131)) ++ ((branch132 ++ branch133) ++ (branch134 ++ branch135))) = true := by native_decide
#print axioms gap128
end CoverToChains.Concrete.Replay.Projected
