import ProjectionLink
import PGap128
import EntryList
import Inputs128
import Inputs129
import Inputs130
import Inputs131
import Inputs132
import Inputs133
import Inputs134
import Inputs135
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part128 : forestPart words (((branch128 ++ branch129) ++ (branch130 ++ branch131)) ++ ((branch132 ++ branch133) ++ (branch134 ++ branch135))) (((group128 ++ group129) ++ (group130 ++ group131)) ++ ((group132 ++ group133) ++ (group134 ++ group135))) = true := from_gaps (S8Blue.Words.glue (S8Blue.Words.glue (S8Blue.Words.glue links128 links129) (S8Blue.Words.glue links130 links131)) (S8Blue.Words.glue (S8Blue.Words.glue links132 links133) (S8Blue.Words.glue links134 links135))) Projected.gap128
#print axioms part128
end CoverToChains.Concrete.Replay
