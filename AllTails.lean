import LayerData
import Tails000
import Tails001
import Tails002
import Tails003
import Tails004
import Tails005
import Tails006
import Tails007
import Tails008
import Tails009
import Tails010
import Tails011
import Tails012
import Tails013
import Tails014
import Tails015
import Tails016
import Tails017
import Tails018
import Tails019
import Tails020
import Tails021
import Tails022
import Tails023
import Tails024
import Tails025
import Tails026
import Tails027
import Tails028
import Tails029
import Tails030
import Tails031
import Tails032
import Tails033
import Tails034
import Tails035
import Tails036
import Tails037
import Tails038
import Tails039
import Tails040
import Tails041
import Tails042
import Tails043
import Tails044
import Tails045
import Tails046
import Tails047
namespace Cut40.Tail
open S8Blue.Walk
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
def residual : List Nat := (List.append (List.append (List.append (List.append (List.append (List.append dst0 dst1) (List.append dst2 dst3)) (List.append (List.append dst4 dst5) (List.append dst6 dst7))) (List.append (List.append (List.append dst8 dst9) (List.append dst10 dst11)) (List.append (List.append dst12 dst13) (List.append dst14 dst15)))) (List.append (List.append (List.append (List.append dst16 dst17) (List.append dst18 dst19)) (List.append (List.append dst20 dst21) (List.append dst22 dst23))) (List.append (List.append (List.append dst24 dst25) (List.append dst26 dst27)) (List.append (List.append dst28 dst29) (List.append dst30 dst31))))) (List.append (List.append (List.append (List.append dst32 dst33) (List.append dst34 dst35)) (List.append (List.append dst36 dst37) (List.append dst38 dst39))) (List.append (List.append (List.append dst40 dst41) (List.append dst42 dst43)) (List.append (List.append dst44 dst45) (List.append dst46 dst47)))))
theorem pruned : Thin Cut40.Data.depth40 residual :=
  (Thin.link (Thin.link (Thin.link (Thin.link (Thin.link (Thin.link narrow0 narrow1) (Thin.link narrow2 narrow3)) (Thin.link (Thin.link narrow4 narrow5) (Thin.link narrow6 narrow7))) (Thin.link (Thin.link (Thin.link narrow8 narrow9) (Thin.link narrow10 narrow11)) (Thin.link (Thin.link narrow12 narrow13) (Thin.link narrow14 narrow15)))) (Thin.link (Thin.link (Thin.link (Thin.link narrow16 narrow17) (Thin.link narrow18 narrow19)) (Thin.link (Thin.link narrow20 narrow21) (Thin.link narrow22 narrow23))) (Thin.link (Thin.link (Thin.link narrow24 narrow25) (Thin.link narrow26 narrow27)) (Thin.link (Thin.link narrow28 narrow29) (Thin.link narrow30 narrow31))))) (Thin.link (Thin.link (Thin.link (Thin.link narrow32 narrow33) (Thin.link narrow34 narrow35)) (Thin.link (Thin.link narrow36 narrow37) (Thin.link narrow38 narrow39))) (Thin.link (Thin.link (Thin.link narrow40 narrow41) (Thin.link narrow42 narrow43)) (Thin.link (Thin.link narrow44 narrow45) (Thin.link narrow46 narrow47)))))
theorem count : residual.length = 675 := by decide +kernel
#print axioms pruned
#print axioms count
end Cut40.Tail
