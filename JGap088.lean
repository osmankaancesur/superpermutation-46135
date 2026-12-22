import ProjectionLink
import PGap088
import EntryList
import Inputs088
import Inputs089
import Inputs090
import Inputs091
import Inputs092
import Inputs093
import Inputs094
import Inputs095
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part88 : forestPart words (((branch88 ++ branch89) ++ (branch90 ++ branch91)) ++ ((branch92 ++ branch93) ++ (branch94 ++ branch95))) (((group88 ++ group89) ++ (group90 ++ group91)) ++ ((group92 ++ group93) ++ (group94 ++ group95))) = true := from_gaps (S8Blue.Words.glue (S8Blue.Words.glue (S8Blue.Words.glue links88 links89) (S8Blue.Words.glue links90 links91)) (S8Blue.Words.glue (S8Blue.Words.glue links92 links93) (S8Blue.Words.glue links94 links95))) Projected.gap88
#print axioms part88
end CoverToChains.Concrete.Replay
