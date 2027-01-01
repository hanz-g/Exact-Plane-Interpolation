import EPI.SeamParameterAtlas

/-! The iterated parameter ring is the actual localization at one polynomial. -/
namespace EPI.Incidence.Coble.ParameterOpen
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open MvPolynomial Image EPI.Incidence.Coble.SplitSections
open EPI.Incidence.Coble.NormalBase EPI.Incidence.Coble.PlaneBlowup
variable {K A B : Type*} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
variable {z w : Fin 2 → K} {a : K}
variable {G : Piece K} {ρ : H 2 K →ₐ[K] A} {σ : Polynomial K →ₐ[K] A}

variable (G)

theorem cleared : ∃ b : Polynomial K, Associated (first G b) (further G) := by
  obtain ⟨n,b,h⟩ := IsLocalization.Away.surj G.den (further G)
  have t : IsUnit (first G G.den ^ n) := (IsLocalization.Away.algebraMap_isUnit G.den).pow _
  refine ⟨b,Associated.symm ?_⟩
  exact ⟨t.unit,h⟩

def clearedNum (G : Piece K) := (cleared G).choose
def principal (G : Piece K) := G.den * clearedNum G

theorem cleared_spec : Associated (first G (clearedNum G)) (further G) :=
  (cleared G).choose_spec

theorem principal_local : IsLocalization.Away (principal G) (Param G) :=
  IsLocalization.Away.mul_of_associated G.den (clearedNum G) (further G) (cleared_spec G)

theorem line_map (z : Polynomial K) : line G z = algebraMap (Polynomial K) (Param G) z := by
  rw [IsScalarTower.algebraMap_apply (Polynomial K) (First G) (Param G)]
  rfl

theorem principal_unit : IsUnit (line G (principal G)) := by
  have := principal_local G
  rw [line_map]
  exact IsLocalization.Away.algebraMap_isUnit (principal G)
end
end EPI.Incidence.Coble.ParameterOpen
