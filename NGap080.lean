import EntryList
import Inputs080
import Inputs081
import Inputs082
import Inputs083
import Inputs084
import Inputs085
import Inputs086
import Inputs087
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part80 : forestPart words (((branch80 ++ branch81) ++ (branch82 ++ branch83)) ++ ((branch84 ++ branch85) ++ (branch86 ++ branch87))) (((group80 ++ group81) ++ (group82 ++ group83)) ++ ((group84 ++ group85) ++ (group86 ++ group87))) = true := by native_decide
#print axioms part80
end CoverToChains.Concrete.Replay
