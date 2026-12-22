import EntryList
import Inputs072
import Inputs073
import Inputs074
import Inputs075
import Inputs076
import Inputs077
import Inputs078
import Inputs079
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part72 : forestPart words (((branch72 ++ branch73) ++ (branch74 ++ branch75)) ++ ((branch76 ++ branch77) ++ (branch78 ++ branch79))) (((group72 ++ group73) ++ (group74 ++ group75)) ++ ((group76 ++ group77) ++ (group78 ++ group79))) = true := by native_decide
#print axioms part72
end CoverToChains.Concrete.Replay
