import Payload
import Remaining
import TaskData
import ThresholdData

/-! Restart the typed root traversal at exactly the states discharged
    by rootPart. The guide and the search are independent premises. -/
namespace CoverToChains.Concrete.Replay
open Replay8 S8Blue S8Blue.Words Blue SuperpermLowerBounds Hunter PreimageChain
open IntervalBound IntervalBound.Traversal Cut40 Cut40.Tail

theorem root_options : LegalOptions [] CoverToChains.choices := by
  intro p x hx
  classical
  have cl := (of_decide_eq_true (List.mem_filter.mp hx).2).1
  exact ⟨cl,by simpa [W.listOf] using cl.disjoint,by simpa [W.listOf] using cl.spare⟩

theorem job_ok {g : Guide.Catalog} (policy : Guide.verified g = true)
    {kids : Marks} {u : Allowed} (allow : Recognizes kids [] u)
    {p : Path} (len : p.length = 40) (sz : Cut.Sizes p)
    {z m : Nat} (hz : z ≤ 71) (hm : m ≤ 71)
    (pos : 1 ≤ score (state (Cut.store p) z m))
    (ok : job grid (Guide.menu g) u (state (Cut.store p) z m) = true) :
    visit CoverToChains.choices (rowScore NRow.len) 72 (listed kids) 729 p z m = true := by
  have ne : p ≠ [] := by intro e; simp [e] at len
  obtain ⟨l,y,rfl⟩ : ∃ l y, p = l++[y] :=
    ⟨p.dropLast,p.getLast ne,(List.dropLast_append_getLast ne).symm⟩
  have sy := sz y (by simp)
  have prev : (l++[y]).getLast? = some y := by simp
  obtain ⟨history_eq,score_eq,low_eq⟩ := unpack_state (Cut.store (l++[y]))
    (show z < 256 by omega) (show m < 256 by omega)
  rw [score_eq] at pos
  have decode : unpackRows 40 (Cut.store (l++[y])) = (l++[y]).map encode := by
    simpa only [len] using unpacked sz
  have w := (Cut.read_snoc (p:=l) sy.2).1
  simp only [job,history_eq,score_eq,low_eq,w,last_code sy.2,decode,
    W.turn_ok y.entry (by omega : y.len-1 ≤ 7)] at ok
  have start : (guided policy).fits (l++[y]) (7-y.len) := begins policy sy.1 prev
  exact simulate (guided policy) root_options 729 sz prev pos start
    (fill_path sz grid) (take_input allow sz) (fun _ => ok)

theorem job_list {g : Guide.Catalog} (policy : Guide.verified g = true)
    {ys : List Sheet} (al : aligned Data.forest ys = true)
    (ok : rootPart words (Guide.menu g) Data.forest ys residual = true) :
    Cut.Ready Fixed.roots 40 729 residual := by
  have v : ∀ x ∈ Data.forest, validate 3 5 11 72 343 x = true := by
    intro x hx
    exact (Bool.and_eq_true_iff.mp (show tested x = true from
      List.all_eq_true.mp Data.passed x hx)).2
  intro p len sz z m hz hm mem
  have live := List.all_eq_true.mp Cut40.Tail.positive _ mem
  exact job_ok policy (payload v al) len sz hz hm (Nat.ble_eq.mp live)
    (List.all_eq_true.mp ok _ mem)

theorem all_jobs (run : Cut.Ready Fixed.roots 40 729 residual) :
    RootRun Fixed.roots := by
  apply Cut.start
  apply Cut.reduce (d:=1) (k:=729) (by decide) Cut40.Data.complete
  intro p plen sz z m hz hm mem
  rcases pruned.cover _ mem with kept|safe
  · exact run p plen sz z m hz hm kept
  have ne : p ≠ [] := by intro e; simp [e] at plen
  have prev : p.getLast? = some (p.getLast ne) :=
    List.getLast?_eq_some_iff.mpr ⟨p.dropLast,(List.dropLast_append_getLast ne).symm⟩
  rw [Cut.restart prev sz hz hm] at safe
  exact Cut.closed _ _ prev sz safe

theorem root_coverage {g : Guide.Catalog} (policy : Guide.verified g = true)
    {ys : List Sheet} (al : aligned Data.forest ys = true)
    (ok : rootPart words (Guide.menu g) Data.forest ys residual = true) :
    One.Roots residual := by
  intro x t first full cl hit _
  have route := root_route _ _ _ _ choices_cover first full cl
  have yes := covers_root _ _ _ (fun y hy => (cl.lengths y hy).2)
    cl.spare hit route (all_jobs (job_list policy al ok))
  simpa only [listed,decide_eq_true_eq] using yes

#print axioms job_ok
#print axioms job_list
#print axioms all_jobs
#print axioms root_coverage
end CoverToChains.Concrete.Replay
