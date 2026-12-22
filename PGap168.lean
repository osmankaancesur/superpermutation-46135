import ProjectionWords
import BlueprintData
namespace CoverToChains.Concrete.Replay.Projected
open S8Blue.Data Replay8.Projection
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem gap168 : Replay8.Projection.forest codes (((branch168 ++ branch169) ++ (branch170 ++ branch171)) ++ ((branch172 ++ branch173) ++ (branch174 ++ branch175))) = true := by native_decide
#print axioms gap168
end CoverToChains.Concrete.Replay.Projected
