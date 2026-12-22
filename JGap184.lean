import ProjectionLink
import PGap184
import EntryList
import Inputs184
import Inputs185
import Inputs186
import Inputs187
import Inputs188
import Inputs189
import Inputs190
import Inputs191
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part184 : forestPart words (((branch184 ++ branch185) ++ (branch186 ++ branch187)) ++ ((branch188 ++ branch189) ++ (branch190 ++ branch191))) (((group184 ++ group185) ++ (group186 ++ group187)) ++ ((group188 ++ group189) ++ (group190 ++ group191))) = true := from_gaps (S8Blue.Words.glue (S8Blue.Words.glue (S8Blue.Words.glue links184 links185) (S8Blue.Words.glue links186 links187)) (S8Blue.Words.glue (S8Blue.Words.glue links188 links189) (S8Blue.Words.glue links190 links191))) Projected.gap184
#print axioms part184
end CoverToChains.Concrete.Replay
