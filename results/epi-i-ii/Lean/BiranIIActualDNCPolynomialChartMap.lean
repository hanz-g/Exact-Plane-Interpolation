import BiranIIActualThreeGeneratorFirstReesChart
import Mathlib.Algebra.MvPolynomial.Eval

/-! The actual τ chart of the first deformation-to-normal-cone blowup in a two-variable
polynomial neighborhood over the original integral base R. -/
namespace BiranII
open AlgebraicGeometry MvPolynomial
noncomputable section
universe u
variable {R : Type u} [CommRing R] [IsDomain R]

abbrev firstDNCPoly (R : Type u) [CommRing R] := MvPolynomial (Fin 2) R

def firstDNCOriginalCenter (τ : R) : Ideal (firstDNCPoly R) :=
  Ideal.span {C τ, X 0, X 1}

def firstDNCTauIndex (τ : R) (hτ : τ ≠ 0) : actualReesIndex (firstDNCOriginalCenter τ) :=
  ⟨C τ, Ideal.subset_span (by simp), fun h => hτ ((C_injective (Fin 2) R) (h.trans C_0.symm))⟩

def firstDNCVarIndex (τ : R) (i : Fin 2) : actualReesIndex (firstDNCOriginalCenter τ) := by
  refine ⟨X i, Ideal.subset_span ?_, X_ne_zero _⟩
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl | rfl <;> simp

abbrev firstDNCActualTauChart (τ : R) (hτ : τ ≠ 0) :=
  actualReesChart (firstDNCOriginalCenter τ) (firstDNCTauIndex τ hτ)

def firstDNCActualRatio (τ : R) (hτ : τ ≠ 0) (i : Fin 2) : firstDNCActualTauChart τ hτ :=
  reesChartRatio (firstDNCOriginalCenter τ) (firstDNCTauIndex τ hτ) (firstDNCVarIndex τ i)

def firstDNCActualPolyToChart (τ : R) (hτ : τ ≠ 0) : firstDNCPoly R →+* firstDNCActualTauChart τ hτ :=
  eval₂Hom ((algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ)).comp C)
    (firstDNCActualRatio τ hτ)

theorem firstDNCActualPolyToChart_C (τ : R) (hτ : τ ≠ 0) (r : R) :
    firstDNCActualPolyToChart τ hτ (C r) =
      algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ) (C r) :=
  eval₂Hom_C _ _ _

theorem firstDNCActualPolyToChart_X (τ : R) (hτ : τ ≠ 0) (i : Fin 2) :
    firstDNCActualPolyToChart τ hτ (X i) = firstDNCActualRatio τ hτ i :=
  eval₂Hom_X' _ _ _

theorem firstDNCActualPolyToChart_X_scaled (τ : R) (hτ : τ ≠ 0) (i : Fin 2) :
    firstDNCActualPolyToChart τ hτ (C τ * X i) =
      algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ) (X i) := by
  rw [map_mul, firstDNCActualPolyToChart_C, firstDNCActualPolyToChart_X]
  exact firstReesChart_ratio_clears_original_coordinate (firstDNCOriginalCenter τ)
    (firstDNCTauIndex τ hτ) (firstDNCVarIndex τ i)

end
end BiranII
