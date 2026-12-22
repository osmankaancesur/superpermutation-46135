import ProjectionLink
import PGap176
import EntryList
import Inputs176
import Inputs177
import Inputs178
import Inputs179
import Inputs180
import Inputs181
import Inputs182
import Inputs183
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part176 : forestPart words (((branch176 ++ branch177) ++ (branch178 ++ branch179)) ++ ((branch180 ++ branch181) ++ (branch182 ++ branch183))) (((group176 ++ group177) ++ (group178 ++ group179)) ++ ((group180 ++ group181) ++ (group182 ++ group183))) = true := from_gaps (S8Blue.Words.glue (S8Blue.Words.glue (S8Blue.Words.glue links176 links177) (S8Blue.Words.glue links178 links179)) (S8Blue.Words.glue (S8Blue.Words.glue links180 links181) (S8Blue.Words.glue links182 links183))) Projected.gap176
#print axioms part176
end CoverToChains.Concrete.Replay
