import EntryList
import Inputs040
import Inputs041
import Inputs042
import Inputs043
import Inputs044
import Inputs045
import Inputs046
import Inputs047
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part40 : forestPart words (((branch40 ++ branch41) ++ (branch42 ++ branch43)) ++ ((branch44 ++ branch45) ++ (branch46 ++ branch47))) (((group40 ++ group41) ++ (group42 ++ group43)) ++ ((group44 ++ group45) ++ (group46 ++ group47))) = true := by native_decide
#print axioms part40
end CoverToChains.Concrete.Replay
