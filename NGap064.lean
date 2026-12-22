import EntryList
import Inputs064
import Inputs065
import Inputs066
import Inputs067
import Inputs068
import Inputs069
import Inputs070
import Inputs071
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part64 : forestPart words (((branch64 ++ branch65) ++ (branch66 ++ branch67)) ++ ((branch68 ++ branch69) ++ (branch70 ++ branch71))) (((group64 ++ group65) ++ (group66 ++ group67)) ++ ((group68 ++ group69) ++ (group70 ++ group71))) = true := by native_decide
#print axioms part64
end CoverToChains.Concrete.Replay
