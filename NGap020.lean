import EntryList
import Inputs020
import Inputs021
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part20 : forestPart words (branch20 ++ branch21) (group20 ++ group21) = true := by native_decide
#print axioms part20
end CoverToChains.Concrete.Replay
