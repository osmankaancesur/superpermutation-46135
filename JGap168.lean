import ProjectionLink
import PGap168
import EntryList
import Inputs168
import Inputs169
import Inputs170
import Inputs171
import Inputs172
import Inputs173
import Inputs174
import Inputs175
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem part168 : forestPart words (((branch168 ++ branch169) ++ (branch170 ++ branch171)) ++ ((branch172 ++ branch173) ++ (branch174 ++ branch175))) (((group168 ++ group169) ++ (group170 ++ group171)) ++ ((group172 ++ group173) ++ (group174 ++ group175))) = true := from_gaps (S8Blue.Words.glue (S8Blue.Words.glue (S8Blue.Words.glue links168 links169) (S8Blue.Words.glue links170 links171)) (S8Blue.Words.glue (S8Blue.Words.glue links172 links173) (S8Blue.Words.glue links174 links175))) Projected.gap168
#print axioms part168
end CoverToChains.Concrete.Replay
