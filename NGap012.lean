import EntryList
import Inputs012
import Inputs013
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part12 : forestPart words (branch12 ++ branch13) (group12 ++ group13) = true := by native_decide
#print axioms part12
end CoverToChains.Concrete.Replay
