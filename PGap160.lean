import ProjectionWords
import BlueprintData
namespace CoverToChains.Concrete.Replay.Projected
open S8Blue.Data Replay8.Projection
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem gap160 : Replay8.Projection.forest codes (((branch160 ++ branch161) ++ (branch162 ++ branch163)) ++ ((branch164 ++ branch165) ++ (branch166 ++ branch167))) = true := by native_decide
#print axioms gap160
end CoverToChains.Concrete.Replay.Projected
