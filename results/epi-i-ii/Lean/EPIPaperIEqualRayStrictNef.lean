import EPIPaperIEqualRayReduction
import EPI.CobleNef
import Mathlib.Analysis.Real.Sqrt

/-! I, Corollary 9.4, on the full signed lattice. At a simultaneous
minimum every nonzero effective integral class, including those of
degree zero, meets the equal ray strictly positively. Conversely
one nef marking suffices to force the generic tests. -/
namespace EPI.Ten.Nagata
open EPI.PolynomialJet EPIOneMarkedRees BiranII Module EPIShared.ActualAtSitesMatrix
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {n : Fin 10 → ℕ} {d m r S : ℕ}

open EPI.Incidence.Coble
variable {P : Fin 10 → K × K} {A : EPI.Incidence.Coble.Div}

def StrictlyNef (P : Fin 10 → K × K) (e : ℝ) (x : Fin 10 → ℝ) : Prop :=
  ∀ ⦃a⦄, Effective P a → a ≠ 0 → 0 < pairing e x a

theorem StrictlyNef.nef {e : ℝ} {x : Fin 10 → ℝ} (s : StrictlyNef P e x) :
    Nef P e x := by
  intro a g
  by_cases l : a = 0
  · simp [l,pairing]
  exact (s g l).le

theorem effective_positive (z : Effective P A) :
    0 < planeDim (ordersOf A) P (A.1.toNat+1) :=
  PlaneProduct.pos_iff.mpr z.2

theorem real_strict (t : Cofinal) (v : VeryGeneral P) :
    StrictlyNef P (Real.sqrt 10) (fun _ => 1) := by
  intro A a e
  simp only [pairing,one_mul,sub_pos]
  have q := a.1
  have h := effective_positive a
  rcases q.eq_or_lt with j|j
  · have b := mixed_bound t v h
    have f : A.1 = 0 := j.symm
    have y : ∀ i, ordersOf A i = 0 := by simpa [f] using b
    have z : ∀ i, A.2 i ≤ 0 := by
      intro i
      have l := y i
      unfold ordersOf at l
      omega
    have neg : ∑ i, A.2 i < 0 := by
      apply Finset.sum_neg' (fun i _ => z i)
      by_contra! u
      apply e
      exact Prod.ext f (funext fun i => le_antisymm (z i) (u i (Finset.mem_univ _)))
    rw [f,Int.cast_zero,mul_zero]
    exact_mod_cast neg
  have k := strict_bound t v (show 0 < A.1.toNat by omega) h
  have s : (∑ i, (ordersOf A i : ℝ)) < Real.sqrt 10 * (A.1.toNat:ℝ) := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    exact_mod_cast k
  rw [← Int.cast_natCast,Int.toNat_of_nonneg q] at s
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) s
  exact_mod_cast (show A.2 i ≤ (ordersOf A i:ℤ) by unfold ordersOf; omega)

theorem real_nef_of_tests (t : Cofinal) (v : VeryGeneral P) :
    Nef P (Real.sqrt 10) (fun _ => 1) := (real_strict t v).nef

theorem tests_of_real_nef (t : Nef P (Real.sqrt 10) (fun _ => 1)) :
    Cofinal := by
  rw [cofinal_iff]
  intro n d gap
  by_contra! j
  have y := (Nat.pos_of_ne_zero j).trans_le (genericDim_le _ P _)
  let a : EPI.Incidence.Coble.Div := (d,fun i => (n i:ℤ))
  have z : Effective P a := by
    refine ⟨Int.natCast_nonneg _,?_⟩
    have u : ordersOf a = n := by funext i; simp [ordersOf,a]
    simpa only [sections,u,a,Int.toNat_natCast] using PlaneProduct.pos_iff.mp y
  have b := t z
  simp only [pairing,a,sub_nonneg,one_mul,Int.cast_natCast] at b
  have l := pow_le_pow_left₀ (by positivity) b 2
  rw [mul_pow,Real.sq_sqrt (by norm_num)] at l
  exact gap.not_ge (by exact_mod_cast l)

theorem real_nef_iff (v : VeryGeneral P) :
    Nef P (Real.sqrt 10) (fun _ => 1) ↔ Cofinal :=
  ⟨tests_of_real_nef,fun t => real_nef_of_tests t v⟩

end
end EPI.Ten.Nagata
