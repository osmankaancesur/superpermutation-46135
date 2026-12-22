import EntryList
import Inputs014
import Inputs015
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part14 : forestPart words (branch14 ++ branch15) (group14 ++ group15) = true := by native_decide
#print axioms part14
end CoverToChains.Concrete.Replay
