import EPIEllipticScalarJetMap
import EPIEllipticUnadjustedRanks

/-! Enlarging rows preserves separation. Removing rows from an isomorphism leaves exactly their number of free coordinates. -/
namespace EPI.Elliptic.Scalar
open Polynomial
set_option autoImplicit false
noncomputable section
variable {K : Type*} [Field K] {n : ℕ} {s : PowerSeries K}

open EPI.Incidence.Coble.TwoWeights
variable {u : ℕ → ℕ} {t c b : PowerSeries K}

open PowerSeries LinearMap
variable {V : Type*} [AddCommGroup V] [Module K V]


variable {F : V →ₗ[K] Rows K n} {w : ℕ → ℕ}
open Module

theorem jets_mono (d : ∀ i ≤ n, u i ≤ w i) :
    ∀ i ≤ n, lengths n u i ≤ lengths n w i := by
  intro i v
  have := d i v
  unfold lengths
  omega

theorem jets_injective (e : Function.Injective (jets u c F)) (d : ∀ i ≤ n, u i ≤ w i) :
    Function.Injective (jets w c F) := by
  intro x y h
  apply e
  funext t
  exact congrFun h (includeJet (jets_mono d) t)

theorem jets_surjective (e : Function.Surjective (jets u c F)) (d : ∀ i ≤ n, w i ≤ u i) :
    Function.Surjective (jets w c F) := by
  intro x
  obtain ⟨y,rfl⟩ := (include_injective (jets_mono d)).surjective_comp_right x
  obtain ⟨a,rfl⟩ := e y
  exact ⟨a,rfl⟩

theorem jets_kernel (e : Function.Bijective (jets u c F)) (d : ∀ i ≤ n, w i ≤ u i) :
    (finrank K (ker (jets w c F)):ℤ) = amount n (lengths n u) - amount n (lengths n w) := by
  have := Module.Finite.of_injective _ e.1
  have j := (jets w c F).finrank_range_add_finrank_ker
  have k := (LinearEquiv.ofBijective _ e).finrank_eq
  rw [range_eq_top.mpr (jets_surjective e.2 d),finrank_top,finrank_pi,k,finrank_pi] at j
  rw [← index_card (show ∀ i ≤ n, 0 ≤ lengths n w i from fun _ _ => Int.natCast_nonneg _),
    ← index_card (show ∀ i ≤ n, 0 ≤ lengths n u i from fun _ _ => Int.natCast_nonneg _)]
  omega

end
end EPI.Elliptic.Scalar
