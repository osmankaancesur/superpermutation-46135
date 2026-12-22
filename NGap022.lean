import EntryList
import Inputs022
import Inputs023
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part22 : forestPart words (branch22 ++ branch23) (group22 ++ group23) = true := by native_decide
#print axioms part22
end CoverToChains.Concrete.Replay
