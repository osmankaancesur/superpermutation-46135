import Tails026.Cap00
import Tails026.Cap01
import Tails026.Cap02
import Tails026.Cap03
import Tails026.Cap04
import Tails026.Cap05
namespace Cut40.Tail
open S8Blue.Walk
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
def src26 : List Nat := [FileCap_Tails026_w1640]
def dst26 : List Nat := []
theorem narrow26 : Thin src26 dst26 := (Thin.drop FileCap_Tails026_w1640done Thin.nil)
#print axioms narrow26
end Cut40.Tail
