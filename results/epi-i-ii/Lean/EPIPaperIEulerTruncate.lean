import EPIPaperIEulerUniform

/-! Remove the arbitrary cover bound using only the known ranks on the closed fibre. -/
namespace EPI.Incidence.Coble.CurveEuler
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked (FieldOfDefinition)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {n : ℕ}
variable {X Y Z U : Scheme.{u}}
open EPI.Incidence.Coble.TwoBranches
open Scheme.Modules

open EPI.Incidence.Coble.PlaneBase (ofRing)
open BiranII.NativeFormalTraitResidueBetti
open BiranII.NativeFlatFiberComparison (betti chi)
open TauCeti.AlgebraicGeometry.Scheme.Modules
variable {R : Type u} [CommRing R] [X.Over (Spec (.of R))]


theorem truncate (M : X.Modules) (p : PrimeSpectrum R)
    (v : ∀ i ≥ 2, betti M p i = 0) {n : ℕ} (hn : n ≥ 2) :
    chi M p n = chi M p 2 := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    unfold chi at ih ⊢
    have h := v n hn
    unfold betti at h
    rw [eulerCharBelow_succ, h, ih]
    simp

theorem compare_two (M : X.Modules) (p q : PrimeSpectrum R)
    (v : ∀ i ≥ 2, betti M q i = 0)
    (h : (∀ i, betti M p i ≤ betti M q i) ∧ ∃ n ≥ 2, chi M p n = chi M q n) :
    (∀ i ≥ 2, betti M p i = 0) ∧ chi M p 2 = chi M q 2 := by
  have u (i : ℕ) (hi : i ≥ 2) := Nat.eq_zero_of_le_zero ((h.1 i).trans_eq (v i hi))
  obtain ⟨n,hn,e⟩ := h.2
  rw [truncate M p u hn,truncate M q v hn] at e
  exact ⟨u,e⟩

end
end EPI.Incidence.Coble.CurveEuler
