import Sheets

namespace S8Blue.Words

theorem pair {α β : Type} {f : α → β → Bool} {x : α} {y : β} {xs ys}
    (head : f x y = true) (tail : both f xs ys = true) :
    both f (x::xs) (y::ys) = true := by rw [both,head,tail]; rfl

theorem tree {n c t : Nat} {kids sheets}
    (num : verified c t = true) (sub : both (aligns n) kids sheets = true) :
    aligns (n+1) (.node c kids) (.node t sheets) = true := by
  rw [aligns,num,sub]
  rfl

theorem leaf {n c t : Nat}
    (num : verified c t = true) : aligns (n+1) (.node c []) (.node t []) = true :=
  tree num rfl

theorem empty (n : Nat) : both (aligns n) [] [] = true := rfl

#print axioms tree
end S8Blue.Words
