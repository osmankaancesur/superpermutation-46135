import ProjectionLink
import PGap096
import EntryList
import Inputs096
import Inputs097
import Inputs098
import Inputs099
import Inputs100
import Inputs101
import Inputs102
import Inputs103
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part96 : forestPart words (((branch96 ++ branch97) ++ (branch98 ++ branch99)) ++ ((branch100 ++ branch101) ++ (branch102 ++ branch103))) (((group96 ++ group97) ++ (group98 ++ group99)) ++ ((group100 ++ group101) ++ (group102 ++ group103))) = true := from_gaps (S8Blue.Words.glue (S8Blue.Words.glue (S8Blue.Words.glue links96 links97) (S8Blue.Words.glue links98 links99)) (S8Blue.Words.glue (S8Blue.Words.glue links100 links101) (S8Blue.Words.glue links102 links103))) Projected.gap96
#print axioms part96
end CoverToChains.Concrete.Replay
