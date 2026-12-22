import EntryList
import Inputs000
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part0 : forestPart words branch0 group0 = true := by native_decide
#print axioms part0
end CoverToChains.Concrete.Replay
