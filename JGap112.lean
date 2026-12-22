import ProjectionLink
import PGap112
import EntryList
import Inputs112
import Inputs113
import Inputs114
import Inputs115
import Inputs116
import Inputs117
import Inputs118
import Inputs119
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part112 : forestPart words (((branch112 ++ branch113) ++ (branch114 ++ branch115)) ++ ((branch116 ++ branch117) ++ (branch118 ++ branch119))) (((group112 ++ group113) ++ (group114 ++ group115)) ++ ((group116 ++ group117) ++ (group118 ++ group119))) = true := from_gaps (S8Blue.Words.glue (S8Blue.Words.glue (S8Blue.Words.glue links112 links113) (S8Blue.Words.glue links114 links115)) (S8Blue.Words.glue (S8Blue.Words.glue links116 links117) (S8Blue.Words.glue links118 links119))) Projected.gap112
#print axioms part112
end CoverToChains.Concrete.Replay
