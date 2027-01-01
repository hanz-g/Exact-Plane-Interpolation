import EPI.MomentTaylor

/-! Dimensional form of the common test for the ordinary jets. Only the chain of the first three factors and nested jet lengths are required. -/

namespace EPI.Moment.Line
noncomputable section
set_option autoImplicit false
open Finset

open Module LinearMap Polynomial

variable {K : Type*} [Field K] {a i j k : ℕ} {e : ℤ} {L R : ℕ → ℤ}
    {q : ℕ → ℕ} {D : ℕ → K[X]}

variable [CharZero K]

local instance (m : ℕ) : FiniteDimensional K (degreeLT K m) :=
  Module.Finite.equiv (degreeLTEquiv K m).symm

theorem Chain.rank_bounds (g : Chain a L D) (w : Nested a q) (e : ℤ) (R : ℕ → ℤ) :
    finrank K (ker (taylorJets a e L R D q)) ≤ excess a R (level a e L q) ∧
    finrank K (Target K a q ⧸ LinearMap.range (taylorJets a e L R D q)) ≤
      shortage a R (level a e L q) := by
  have k := (taylorJets a e L R D q).finrank_range_add_finrank_ker
  have t := (LinearMap.range (taylorJets a e L R D q)).finrank_quotient_add_finrank
  have u := (g.defects R e q).1
  have v := source_target K a e L R q
  have h := defect_identity a R (level a e L q)
  rw [taylor_kernel w] at k ⊢
  exact ⟨u,by omega⟩

theorem Chain.lower (g : Chain a L D) (w : Nested a q) (r : Decreasing a R)
    (d : Dominates a R (level a e L q)) : Function.Injective (taylorJets a e L R D q) := by
  rw [← ker_eq_bot,taylor_kernel w]
  exact ker_eq_bot.mpr (g.injective r d)

theorem Chain.upper (g : Chain a L D) (w : Nested a q) (r : Decreasing a R)
    (d : Dominates a (level a e L q) R) : Function.Surjective (taylorJets a e L R D q) := by
  have y := (g.rank_bounds w e R).2
  rw [(shortage_zero r).mpr d] at y
  have h := (LinearMap.range (taylorJets a e L R D q)).finrank_quotient_add_finrank
  exact range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))

omit [CharZero K] in
theorem Chain.increasing (g : Chain a L D) (b : i ≤ j) (u : j < a) : L i ≤ L j := by
  have h := natDegree_le_of_dvd (g.nested i j b u) (g.nonzero _ (b.trans_lt u))
  have := g.degree _ u
  have := g.degree _ (b.trans_lt u)
  omega

end
end EPI.Moment.Line
