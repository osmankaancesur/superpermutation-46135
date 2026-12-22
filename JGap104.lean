import ProjectionLink
import PGap104
import EntryList
import Inputs104
import Inputs105
import Inputs106
import Inputs107
import Inputs108
import Inputs109
import Inputs110
import Inputs111
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part104 : forestPart words (((branch104 ++ branch105) ++ (branch106 ++ branch107)) ++ ((branch108 ++ branch109) ++ (branch110 ++ branch111))) (((group104 ++ group105) ++ (group106 ++ group107)) ++ ((group108 ++ group109) ++ (group110 ++ group111))) = true := from_gaps (S8Blue.Words.glue (S8Blue.Words.glue (S8Blue.Words.glue links104 links105) (S8Blue.Words.glue links106 links107)) (S8Blue.Words.glue (S8Blue.Words.glue links108 links109) (S8Blue.Words.glue links110 links111))) Projected.gap104
#print axioms part104
end CoverToChains.Concrete.Replay
