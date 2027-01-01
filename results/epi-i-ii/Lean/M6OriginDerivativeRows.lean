import M6WordsSeed

namespace PaperI.M6F17
namespace Origin

private theorem degBound {m : Nat} {v : Nat × Nat} (h : v ∈ pairs m) : v.1 + v.2 < m := by
  obtain ⟨s,hs,hv⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  have h1 := List.mem_range.mp hs
  have h2 := List.mem_range.mp ha
  change a+(s-a)<m
  omega

theorem originCoeff (a k : Nat) (ha : a < 20) (hk : k < 6) :
    smallCoeff 0 a k = if a=k then 1 else 0 := by
  rw [smallCoeff_correct 0 a k ha hk]
  rcases lt_trichotomy a k with h|rfl|h
  · simp [Nat.choose_eq_zero_of_lt h,ne_of_lt h]
  · simp
  · have hn : 0 < a-k := by omega
    simp [Nat.zero_pow hn,ne_of_gt h]

def basis (q : Nat × Nat) : Nat :=
  ((pairs 20).map (fun c => if c=q then (1:Nat) else 0)).foldr (fun a tail => a+65536*tail) 0

private def btest (j : Nat) : Bool := basis ((pairs 6).getD j (0,0)) == hasseRows.getD j 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem bconfirmed : (List.range 21).all btest = true := by rfl

theorem site0 (j : Fin 21) : actualPackedRow (0+j.val) = hasseRows.getD (0+j.val) 0 := by
  simp only [Nat.zero_add]
  have hj : j.val < (pairs 6).length := by
    have h : (pairs 6).length = 21 := by decide
    rw [h]; exact j.isLt
  let q := (pairs 6).getD j.val (0,0)
  have hq : q ∈ pairs 6 := by
    dsimp [q]
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
    exact List.getElem_mem hj
  have k := degBound hq
  have hrow : actualPackedRow j.val = basis q := by
    unfold actualPackedRow basis
    rw [Nat.div_eq_of_lt j.isLt,Nat.mod_eq_of_lt j.isLt]
    change ((pairs 20).map (fun c => (smallCoeff 0 c.1 q.1 * smallCoeff 17 c.2 q.2)%17)).foldr _ 0 = _
    apply congrArg (List.foldr (fun a tail : Nat => a+65536*tail) 0)
    apply List.map_congr_left
    intro c hc
    have h := degBound hc
    have hy : smallCoeff 17 c.2 q.2 = smallCoeff 0 c.2 q.2 := rfl
    rw [hy,originCoeff c.1 q.1 (by omega) (by omega), originCoeff c.2 q.2 (by omega) (by omega)]
    by_cases h1 : c.1=q.1 <;> by_cases h2 : c.2=q.2
    · simp [Prod.ext h1 h2]
    · have ne : c ≠ q := fun eq => h2 (congrArg Prod.snd eq)
      simp [h1,h2,ne]
    · have ne : c ≠ q := fun eq => h1 (congrArg Prod.fst eq)
      simp [h1,h2,ne]
    · have ne : c ≠ q := fun eq => h1 (congrArg Prod.fst eq)
      simp [h1,h2,ne]
  exact hrow.trans (beq_iff_eq.mp ((List.all_eq_true (l := List.range 21) (p := btest)).mp bconfirmed j.val (List.mem_range.mpr j.isLt)))
end Origin
end PaperI.M6F17
