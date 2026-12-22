import ProjectionWords
import BlueprintData
namespace CoverToChains.Concrete.Replay.Projected
open S8Blue.Data Replay8.Projection
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem gap88 : Replay8.Projection.forest codes (((branch88 ++ branch89) ++ (branch90 ++ branch91)) ++ ((branch92 ++ branch93) ++ (branch94 ++ branch95))) = true := by native_decide
#print axioms gap88
end CoverToChains.Concrete.Replay.Projected
