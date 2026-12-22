import EntryList
import Inputs030
import Inputs031
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part30 : forestPart words (branch30 ++ branch31) (group30 ++ group31) = true := by native_decide
#print axioms part30
end CoverToChains.Concrete.Replay
