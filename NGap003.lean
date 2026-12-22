import EntryList
import Inputs003
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part3 : forestPart words branch3 group3 = true := by native_decide
#print axioms part3
end CoverToChains.Concrete.Replay
