import WordFacts
import FastCases

/-! Common vocabulary for the numerical checks. This module introduces
    no computation axiom. Compiler-assisted jobs are separate imports. -/
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Words Replay8 SuperpermLowerBounds Hunter

def words := vertices.map W.vertexCode

theorem vocab (v : Vtx 8) : W.vertexCode v ∈ words :=
  List.mem_map_of_mem (f:=W.vertexCode) (vertices_all v)

theorem union {xs ys us vs}
    (p : forestPart words xs us = true)
    (q : forestPart words ys vs = true) :
    forestPart words (xs++ys) (us++vs) = true :=
  both_join p q

#print axioms vocab
#print axioms union
end CoverToChains.Concrete.Replay
