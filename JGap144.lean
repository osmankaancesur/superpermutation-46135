import ProjectionLink
import PGap144
import EntryList
import Inputs144
import Inputs145
import Inputs146
import Inputs147
import Inputs148
import Inputs149
import Inputs150
import Inputs151
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part144 : forestPart words (((branch144 ++ branch145) ++ (branch146 ++ branch147)) ++ ((branch148 ++ branch149) ++ (branch150 ++ branch151))) (((group144 ++ group145) ++ (group146 ++ group147)) ++ ((group148 ++ group149) ++ (group150 ++ group151))) = true := from_gaps (S8Blue.Words.glue (S8Blue.Words.glue (S8Blue.Words.glue links144 links145) (S8Blue.Words.glue links146 links147)) (S8Blue.Words.glue (S8Blue.Words.glue links148 links149) (S8Blue.Words.glue links150 links151))) Projected.gap144
#print axioms part144
end CoverToChains.Concrete.Replay
