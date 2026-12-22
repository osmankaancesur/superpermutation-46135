import EntryList
import Inputs032
import Inputs033
import Inputs034
import Inputs035
import Inputs036
import Inputs037
import Inputs038
import Inputs039
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part32 : forestPart words (((branch32 ++ branch33) ++ (branch34 ++ branch35)) ++ ((branch36 ++ branch37) ++ (branch38 ++ branch39))) (((group32 ++ group33) ++ (group34 ++ group35)) ++ ((group36 ++ group37) ++ (group38 ++ group39))) = true := by native_decide
#print axioms part32
end CoverToChains.Concrete.Replay
