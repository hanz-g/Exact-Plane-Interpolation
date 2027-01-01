import M6CompactBooksOnly
namespace PaperI.M6F17.Compact
open PaperI.M6F17
private theorem degBound {m : Nat} {v : Nat×Nat} (h : v ∈ pairs m) : v.1+v.2<m := by
  obtain ⟨s,hs,hv⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  have h1 := List.mem_range.mp hs
  have h2 := List.mem_range.mp ha
  change a+(s-a)<m
  omega
def fastRow (site j : Nat) : Nat :=
  let kl := (pairs 6).getD j (0,0)
  let X := line site kl.1
  let Y := line (Ys.getD site 0) kl.2
  ((pairs 20).map (fun c => (val X c.1 * val Y c.2)%17)).foldr (fun a tail => a+65536*tail) 0
/-- Site, homogeneous total degree, and both derivative indices are unchanged. -/
theorem fastRow_exact (s : Fin 10) (j : Fin 21) : fastRow s.val j.val = actualPackedRow (21*s.val+j.val) := by
  have d1 : (21*s.val+j.val)/21=s.val := by have := j.isLt; omega
  have d2 : (21*s.val+j.val)%21=j.val := by have := j.isLt; omega
  have hj : j.val < (pairs 6).length := by
    have hh : (pairs 6).length = 21 := by decide
    exact lt_of_lt_of_eq j.isLt hh.symm
  have klem : (pairs 6).getD j.val (0,0) = (pairs 6)[j.val] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rfl
  have kb := degBound (List.getElem_mem hj)
  unfold fastRow actualPackedRow
  simp only [d1,d2,klem]
  apply congrArg (List.foldr (fun a tail : Nat => a+65536*tail) 0)
  apply List.map_congr_left
  intro c hc
  have h := degBound hc
  rw [val_line _ _ _ (by omega) (by omega),val_line _ _ _ (by omega) (by omega)]
end PaperI.M6F17.Compact
