import EPI.CobleRoots
import EPI.CobleTests

/-! Plane effectivity with signed exceptional coefficients. The finite computation excludes both signs, including all 45 exceptional differences. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

def ordersOf (a : Div) (i : Ten) := (a.2 i).toNat

def sections (v : Ten → K × K) (a : Div) :=
  EPI.PolynomialJet.system (ordersOf a) v a.1.toNat

def Effective (v : Ten → K × K) (a : Div) :=
  0 ≤ a.1 ∧ ∃ f ∈ sections v a, f ≠ 0

theorem Root.opposite (h : Root a) : Root (-a) := by
  have l := h.orth
  unfold Kdot at l
  exact ⟨by simp [Kdot,l],by rw [norm_neg,h.neg]⟩

theorem Root.positive_entry (h : Root a) (d : a.1 = 0) : ∃ i, 0 < a.2 i := by
  by_contra! e
  have t := h.orth
  rw [k_formula,d,mul_zero,sub_zero] at t
  have u := (sum_eq_zero_iff_of_nonpos (fun i _ => e i)).mp t
  have k := h.neg
  rw [norm_formula,d,show a.2 = 0 from funext fun i => u i (mem_univ _)] at k
  norm_num at k

theorem Effective.positive (t : Effective v a) (r : Root a) : 0 < a.1 := by
  obtain ⟨d,f,h,n⟩ := t
  by_contra! l
  have z := le_antisymm l d
  obtain ⟨i,e⟩ := r.positive_entry z
  obtain ⟨g,s⟩ := (mem_system _ _ _ _).mp h
  have b : f.totalDegree = 0 := by simpa [z] using g
  have c := (marked_iff _ _ f).mp (s i) 0 0 (by unfold ordersOf;omega)
  rw [totalDegree_eq_zero_iff_eq_C.mp b,shift_C] at c
  simp [EPI.PolynomialJet.index] at c
  exact n ((totalDegree_eq_zero_iff_eq_C.mp b).trans (by rw [c,map_zero]))

theorem rep_excluded (e : FieldOfDefinition →+* K) {m : ℕ}
    (h : m < 1024) (u : size m = 2 ∨ deg m ≠ 0) :
    ¬Effective (site (point e)) (rep m) ∧ ¬Effective (site (point e)) (-(rep m)) := by
  have r := rep_root u
  constructor
  · intro t
    have p : (0:ℤ) < deg m := t.positive r
    have d : deg m ≠ 0 := by omega
    obtain ⟨_,f,w,n⟩ := t
    have j : ordersOf (rep m) = orders m := funext fun i => by
      rw [ordersOf,rep_pos d,Int.toNat_natCast]
    rw [sections,j,show (rep m).1.toNat = deg m by simp [rep],no_polynomial e h d] at w
    exact n w
  intro a
  have w := a.positive r.opposite
  change 0 < -(rep m).1 at w
  exact (not_lt_of_ge (neg_nonpos.mpr (rep_bound m).1)) w

end
end EPI.Incidence.Coble
