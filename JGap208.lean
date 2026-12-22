import ProjectionLink
import PGap208
import EntryList
import Inputs208
import Inputs209
import Inputs210
import Inputs211
import Inputs212
import Inputs213
import Inputs214
import Inputs215
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part208 : forestPart words (((branch208 ++ branch209) ++ (branch210 ++ branch211)) ++ ((branch212 ++ branch213) ++ (branch214 ++ branch215))) (((group208 ++ group209) ++ (group210 ++ group211)) ++ ((group212 ++ group213) ++ (group214 ++ group215))) = true := from_gaps (S8Blue.Words.glue (S8Blue.Words.glue (S8Blue.Words.glue links208 links209) (S8Blue.Words.glue links210 links211)) (S8Blue.Words.glue (S8Blue.Words.glue links212 links213) (S8Blue.Words.glue links214 links215))) Projected.gap208
#print axioms part208
end CoverToChains.Concrete.Replay
