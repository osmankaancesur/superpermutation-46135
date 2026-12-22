import ProjectionWords
import BlueprintData
namespace CoverToChains.Concrete.Replay.Projected
open S8Blue.Data Replay8.Projection
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem gap136 : Replay8.Projection.forest codes (((branch136 ++ branch137) ++ (branch138 ++ branch139)) ++ ((branch140 ++ branch141) ++ (branch142 ++ branch143))) = true := by native_decide
#print axioms gap136
end CoverToChains.Concrete.Replay.Projected
