import ProjectionLink
import PGap192
import EntryList
import Inputs192
import Inputs193
import Inputs194
import Inputs195
import Inputs196
import Inputs197
import Inputs198
import Inputs199
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part192 : forestPart words (((branch192 ++ branch193) ++ (branch194 ++ branch195)) ++ ((branch196 ++ branch197) ++ (branch198 ++ branch199))) (((group192 ++ group193) ++ (group194 ++ group195)) ++ ((group196 ++ group197) ++ (group198 ++ group199))) = true := from_gaps (S8Blue.Words.glue (S8Blue.Words.glue (S8Blue.Words.glue links192 links193) (S8Blue.Words.glue links194 links195)) (S8Blue.Words.glue (S8Blue.Words.glue links196 links197) (S8Blue.Words.glue links198 links199))) Projected.gap192
#print axioms part192
end CoverToChains.Concrete.Replay
