import EntryList
import Inputs018
import Inputs019
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part18 : forestPart words (branch18 ++ branch19) (group18 ++ group19) = true := by native_decide
#print axioms part18
end CoverToChains.Concrete.Replay
