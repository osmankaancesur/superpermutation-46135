import EntryList
import Inputs005
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part5 : forestPart words branch5 group5 = true := by native_decide
#print axioms part5
end CoverToChains.Concrete.Replay
