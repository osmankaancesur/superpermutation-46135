import AllInputs
import NGap000
import NGap001
import NGap002
import NGap003
import NGap004
import NGap005
import NGap006
import NGap007
import JGap216
import NGap008
import NGap010
import NGap012
import NGap014
import NGap016
import NGap018
import NGap020
import NGap022
import NGap024
import NGap026
import NGap028
import NGap030
import NGap032
import NGap040
import NGap048
import NGap056
import NGap064
import NGap072
import NGap080
import JGap088
import JGap096
import JGap104
import JGap112
import JGap120
import JGap128
import JGap136
import JGap144
import JGap152
import JGap160
import JGap168
import JGap176
import JGap184
import JGap192
import JGap200
import JGap208
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem gap_results : forestPart words forest sheets = true :=
  (union (union (union (union (union (union (union (union part0 part1) (union part2 part3)) (union (union part4 part5) (union part6 part7))) (union (union part8 part10) (union part12 part14))) (union (union (union part16 part18) (union part20 part22)) (union (union part24 part26) (union part28 part30)))) (union (union part32 part40) (union part48 part56))) (union (union (union part64 part72) (union part80 part88)) (union (union part96 part104) (union part112 part120)))) (union (union (union (union part128 part136) (union part144 part152)) (union (union part160 part168) (union part176 part184))) (union (union part192 part200) (union part208 part216))))
#print axioms gap_results
end CoverToChains.Concrete.Replay
