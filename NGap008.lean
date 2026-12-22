import EntryList
import Inputs008
import Inputs009
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part8 : forestPart words (branch8 ++ branch9) (group8 ++ group9) = true := by native_decide
#print axioms part8
end CoverToChains.Concrete.Replay
