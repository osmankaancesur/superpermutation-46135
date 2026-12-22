import EntryList
import Inputs004
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part4 : forestPart words branch4 group4 = true := by native_decide
#print axioms part4
end CoverToChains.Concrete.Replay
