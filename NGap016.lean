import EntryList
import Inputs016
import Inputs017
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part16 : forestPart words (branch16 ++ branch17) (group16 ++ group17) = true := by native_decide
#print axioms part16
end CoverToChains.Concrete.Replay
