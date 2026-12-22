import EntryList
import Inputs006
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part6 : forestPart words branch6 group6 = true := by native_decide
#print axioms part6
end CoverToChains.Concrete.Replay
