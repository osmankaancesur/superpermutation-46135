import EntryList
import Inputs056
import Inputs057
import Inputs058
import Inputs059
import Inputs060
import Inputs061
import Inputs062
import Inputs063
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part56 : forestPart words (((branch56 ++ branch57) ++ (branch58 ++ branch59)) ++ ((branch60 ++ branch61) ++ (branch62 ++ branch63))) (((group56 ++ group57) ++ (group58 ++ group59)) ++ ((group60 ++ group61) ++ (group62 ++ group63))) = true := by native_decide
#print axioms part56
end CoverToChains.Concrete.Replay
