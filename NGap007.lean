import EntryList
import Inputs007
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part7 : forestPart words branch7 group7 = true := by native_decide
#print axioms part7
end CoverToChains.Concrete.Replay
