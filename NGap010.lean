import EntryList
import Inputs010
import Inputs011
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part10 : forestPart words (branch10 ++ branch11) (group10 ++ group11) = true := by native_decide
#print axioms part10
end CoverToChains.Concrete.Replay
