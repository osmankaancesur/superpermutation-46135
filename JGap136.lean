import ProjectionLink
import PGap136
import EntryList
import Inputs136
import Inputs137
import Inputs138
import Inputs139
import Inputs140
import Inputs141
import Inputs142
import Inputs143
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part136 : forestPart words (((branch136 ++ branch137) ++ (branch138 ++ branch139)) ++ ((branch140 ++ branch141) ++ (branch142 ++ branch143))) (((group136 ++ group137) ++ (group138 ++ group139)) ++ ((group140 ++ group141) ++ (group142 ++ group143))) = true := from_gaps (S8Blue.Words.glue (S8Blue.Words.glue (S8Blue.Words.glue links136 links137) (S8Blue.Words.glue links138 links139)) (S8Blue.Words.glue (S8Blue.Words.glue links140 links141) (S8Blue.Words.glue links142 links143))) Projected.gap136
#print axioms part136
end CoverToChains.Concrete.Replay
