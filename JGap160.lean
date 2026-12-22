import ProjectionLink
import PGap160
import EntryList
import Inputs160
import Inputs161
import Inputs162
import Inputs163
import Inputs164
import Inputs165
import Inputs166
import Inputs167
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part160 : forestPart words (((branch160 ++ branch161) ++ (branch162 ++ branch163)) ++ ((branch164 ++ branch165) ++ (branch166 ++ branch167))) (((group160 ++ group161) ++ (group162 ++ group163)) ++ ((group164 ++ group165) ++ (group166 ++ group167))) = true := from_gaps (S8Blue.Words.glue (S8Blue.Words.glue (S8Blue.Words.glue links160 links161) (S8Blue.Words.glue links162 links163)) (S8Blue.Words.glue (S8Blue.Words.glue links164 links165) (S8Blue.Words.glue links166 links167))) Projected.gap160
#print axioms part160
end CoverToChains.Concrete.Replay
