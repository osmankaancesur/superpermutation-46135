import ProjectionWords
import BlueprintData
namespace CoverToChains.Concrete.Replay.Projected
open S8Blue.Data Replay8.Projection
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem gap216 : Replay8.Projection.forest codes branch216 = true := by native_decide
#print axioms gap216
end CoverToChains.Concrete.Replay.Projected
