import JRoot000
import JRoot001
import JRoot002
import JRoot003
import JRoot004
import JRoot005
import JRoot006
import JRoot007
import JRoot008
import JRoot009
import JRoot010
import JRoot011
import JRoot012
import JRoot013
import JRoot014
import JRoot015
import JRoot016
import JRoot017
import JRoot018
import JRoot019
import JRoot020
import JRoot021
import JRoot022
import JRoot023
import JRoot024
import JRoot025
import JRoot026
import JRoot027
import JRoot028
import JRoot029
import JRoot030
import JRoot031
import JRoot032
import JRoot033
import JRoot034
import JRoot035
import JRoot036
import JRoot037
import JRoot038
import JRoot039
import JRoot040
import JRoot041
import JRoot042
import JRoot043
import JRoot044
import JRoot045
import JRoot046
import JRoot047
import JRoot048
import JRoot049
import JRoot050
import JRoot051
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Data Replay8
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
open Replay8.Guide.Data Cut40.Tail
private theorem combine {xs ys : List Nat}
    (a : rootPart words program forest sheets xs = true)
    (b : rootPart words program forest sheets ys = true) :
    rootPart words program forest sheets (xs++ys) = true := by
  unfold rootPart at *
  rw [List.all_append,a,b]; rfl
theorem root_results : rootPart words program forest sheets residual = true := by
  rw [← jobs_eq]
  exact (combine (combine (combine (combine (combine (combine batch0 batch1) (combine batch2 batch3)) (combine (combine batch4 batch5) (combine batch6 batch7))) (combine (combine (combine batch8 batch9) (combine batch10 batch11)) (combine (combine batch12 batch13) (combine batch14 batch15)))) (combine (combine (combine (combine batch16 batch17) (combine batch18 batch19)) (combine (combine batch20 batch21) (combine batch22 batch23))) (combine (combine (combine batch24 batch25) (combine batch26 batch27)) (combine (combine batch28 batch29) (combine batch30 batch31))))) (combine (combine (combine (combine (combine batch32 batch33) (combine batch34 batch35)) (combine (combine batch36 batch37) (combine batch38 batch39))) (combine (combine (combine batch40 batch41) (combine batch42 batch43)) (combine (combine batch44 batch45) (combine batch46 batch47)))) (combine (combine batch48 batch49) (combine batch50 batch51))))
#print axioms root_results
end CoverToChains.Concrete.Replay
