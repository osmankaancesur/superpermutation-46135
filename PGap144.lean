import ProjectionWords
import BlueprintData
namespace CoverToChains.Concrete.Replay.Projected
open S8Blue.Data Replay8.Projection
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem gap144 : Replay8.Projection.forest codes (((branch144 ++ branch145) ++ (branch146 ++ branch147)) ++ ((branch148 ++ branch149) ++ (branch150 ++ branch151))) = true := by native_decide
#print axioms gap144
end CoverToChains.Concrete.Replay.Projected
