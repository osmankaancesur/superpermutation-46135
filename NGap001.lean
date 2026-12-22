import EntryList
import Inputs001
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part1 : forestPart words branch1 group1 = true := by native_decide
#print axioms part1
end CoverToChains.Concrete.Replay
