import EntryList
import Inputs002
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part2 : forestPart words branch2 group2 = true := by native_decide
#print axioms part2
end CoverToChains.Concrete.Replay
