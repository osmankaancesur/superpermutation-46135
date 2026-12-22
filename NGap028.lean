import EntryList
import Inputs028
import Inputs029
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part28 : forestPart words (branch28 ++ branch29) (group28 ++ group29) = true := by native_decide
#print axioms part28
end CoverToChains.Concrete.Replay
