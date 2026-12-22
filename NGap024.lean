import EntryList
import Inputs024
import Inputs025
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part24 : forestPart words (branch24 ++ branch25) (group24 ++ group25) = true := by native_decide
#print axioms part24
end CoverToChains.Concrete.Replay
