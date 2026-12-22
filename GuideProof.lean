import Menu000
import Menu004
import Menu008
import Menu012
import Menu016
import Menu020
import Menu024
import Menu028
import Menu032
import Menu036
import Menu040
import Menu044
import Menu048
import Menu052
import Menu056
import Menu060
namespace Replay8.Guide.Data
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
private theorem merge {xs ys : List Profile} (a : passes catalog xs = true)
    (b : passes catalog ys = true) : passes catalog (xs++ys) = true := by
  unfold passes at *
  rw [List.all_append,a,b]; rfl
theorem checked : verified catalog = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_⟩
  unfold catalog
  rw [List.toList_toArray]
  exact (merge (merge (merge (merge (merge (merge ok0 ok1) (merge ok2 ok3)) (merge (merge ok4 ok5) (merge ok6 ok7))) (merge (merge (merge ok8 ok9) (merge ok10 ok11)) (merge (merge ok12 ok13) (merge ok14 ok15)))) (merge (merge (merge (merge ok16 ok17) (merge ok18 ok19)) (merge (merge ok20 ok21) (merge ok22 ok23))) (merge (merge (merge ok24 ok25) (merge ok26 ok27)) (merge (merge ok28 ok29) (merge ok30 ok31))))) (merge (merge (merge (merge (merge ok32 ok33) (merge ok34 ok35)) (merge (merge ok36 ok37) (merge ok38 ok39))) (merge (merge (merge ok40 ok41) (merge ok42 ok43)) (merge (merge ok44 ok45) (merge ok46 ok47)))) (merge (merge (merge (merge ok48 ok49) (merge ok50 ok51)) (merge (merge ok52 ok53) (merge ok54 ok55))) (merge (merge (merge ok56 ok57) (merge ok58 ok59)) (merge (merge ok60 ok61) ok62)))))
#print axioms checked
end Replay8.Guide.Data
