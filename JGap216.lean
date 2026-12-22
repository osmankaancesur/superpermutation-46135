import ProjectionLink
import PGap216
import EntryList
import Inputs216
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part216 : forestPart words branch216 group216 = true := from_gaps links216 Projected.gap216
#print axioms part216
end CoverToChains.Concrete.Replay
