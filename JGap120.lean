import ProjectionLink
import PGap120
import EntryList
import Inputs120
import Inputs121
import Inputs122
import Inputs123
import Inputs124
import Inputs125
import Inputs126
import Inputs127
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part120 : forestPart words (((branch120 ++ branch121) ++ (branch122 ++ branch123)) ++ ((branch124 ++ branch125) ++ (branch126 ++ branch127))) (((group120 ++ group121) ++ (group122 ++ group123)) ++ ((group124 ++ group125) ++ (group126 ++ group127))) = true := from_gaps (S8Blue.Words.glue (S8Blue.Words.glue (S8Blue.Words.glue links120 links121) (S8Blue.Words.glue links122 links123)) (S8Blue.Words.glue (S8Blue.Words.glue links124 links125) (S8Blue.Words.glue links126 links127))) Projected.gap120
#print axioms part120
end CoverToChains.Concrete.Replay
