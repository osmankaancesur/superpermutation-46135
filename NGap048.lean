import EntryList
import Inputs048
import Inputs049
import Inputs050
import Inputs051
import Inputs052
import Inputs053
import Inputs054
import Inputs055
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part48 : forestPart words (((branch48 ++ branch49) ++ (branch50 ++ branch51)) ++ ((branch52 ++ branch53) ++ (branch54 ++ branch55))) (((group48 ++ group49) ++ (group50 ++ group51)) ++ ((group52 ++ group53) ++ (group54 ++ group55))) = true := by native_decide
#print axioms part48
end CoverToChains.Concrete.Replay
