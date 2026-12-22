import ProjectionLink
import PRoot003
import EntryList
import AllInputs
import GuideData
import TaskData
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
open Replay8.Guide.Data Cut40.Tail
theorem batch3 : rootPart words program forest sheets jobs3 = true := from_roots built Projected.root3
#print axioms batch3
end CoverToChains.Concrete.Replay
