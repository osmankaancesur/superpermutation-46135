import EntryList
import Inputs026
import Inputs027
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part26 : forestPart words (branch26 ++ branch27) (group26 ++ group27) = true := by native_decide
#print axioms part26
end CoverToChains.Concrete.Replay
