import ProjectionLink
import PGap152
import EntryList
import Inputs152
import Inputs153
import Inputs154
import Inputs155
import Inputs156
import Inputs157
import Inputs158
import Inputs159
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part152 : forestPart words (((branch152 ++ branch153) ++ (branch154 ++ branch155)) ++ ((branch156 ++ branch157) ++ (branch158 ++ branch159))) (((group152 ++ group153) ++ (group154 ++ group155)) ++ ((group156 ++ group157) ++ (group158 ++ group159))) = true := from_gaps (S8Blue.Words.glue (S8Blue.Words.glue (S8Blue.Words.glue links152 links153) (S8Blue.Words.glue links154 links155)) (S8Blue.Words.glue (S8Blue.Words.glue links156 links157) (S8Blue.Words.glue links158 links159))) Projected.gap152
#print axioms part152
end CoverToChains.Concrete.Replay
