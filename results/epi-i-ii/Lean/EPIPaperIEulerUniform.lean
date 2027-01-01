import EPIPaperIEulerResidue

/-! A vanishing bound over the closed point suffices on an arbitrary noetherian local base. -/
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
variable [IsLocalRing R] [IsNoetherianRing R] [CompactSpace X]
variable [IsAffineHom (pullback.diagonal (terminal.from X))]

theorem local_comparison (M : X.Modules) [M.IsQuasicoherent]
    (flat : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
    (fin : ∀ n, Module.Finite R (Cohomology M n))
    (p : PrimeSpectrum R) :
    (∀ i, betti M p i ≤ betti M (IsLocalRing.closedPoint R) i) ∧
    ∃ n ≥ 2, chi M p n = chi M (IsLocalRing.closedPoint R) n := by
  let q := IsLocalRing.closedPoint R
  have z := IsLocalRing.specializes_closedPoint p
  constructor
  · intro i
    have f : UpperSemicontinuous (fun x : PrimeSpectrum R => betti M x i) :=
      upperSemicontinuous_finrank_cohomology_fiber M flat fin i
    exact Nat.le_of_lt_succ (z.mem_open (f.isOpen_preimage (betti M q i+1)) (Nat.lt_succ_self _))
  obtain ⟨ι, _, _, U, hU, cover⟩ := X.exists_finite_linearOrder_cover_isAffineOpen_inf
  let n := max 2 (Nat.card ι)
  have f : IsLocallyConstant (fun x : PrimeSpectrum R => chi M x n) :=
    isLocallyConstant_eulerCharBelow_fiber_of_card_le M U hU cover flat fin (le_max_right _ _)
  exact ⟨n,le_max_left _ _,z.mem_open (IsLocallyConstant.iff_isOpen_fiber.mp f (chi M q n))
    (Set.mem_singleton _)⟩

end
end EPI.Incidence.Coble.CurveEuler
