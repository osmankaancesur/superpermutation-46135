import ProjectionLink
import PGap200
import EntryList
import Inputs200
import Inputs201
import Inputs202
import Inputs203
import Inputs204
import Inputs205
import Inputs206
import Inputs207
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part200 : forestPart words (((branch200 ++ branch201) ++ (branch202 ++ branch203)) ++ ((branch204 ++ branch205) ++ (branch206 ++ branch207))) (((group200 ++ group201) ++ (group202 ++ group203)) ++ ((group204 ++ group205) ++ (group206 ++ group207))) = true := from_gaps (S8Blue.Words.glue (S8Blue.Words.glue (S8Blue.Words.glue links200 links201) (S8Blue.Words.glue links202 links203)) (S8Blue.Words.glue (S8Blue.Words.glue links204 links205) (S8Blue.Words.glue links206 links207))) Projected.gap200
#print axioms part200
end CoverToChains.Concrete.Replay
