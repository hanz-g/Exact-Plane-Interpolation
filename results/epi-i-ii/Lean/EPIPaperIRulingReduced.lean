import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import EPIPaperIRulingOval

/-! Radicality of the ideal of any scheme-theoretic union of images of reduced sources. -/
namespace EPI.Incidence.Coble.RulingPoint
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
variable {X Y Z U : Scheme.{u}} {J : U.IdealSheafData}
variable {I O L : J.blowup.IdealSheafData} {t : Tags K J n}
variable {b : X ⟶ U} {φ : X ⟶ SpecOf K} {f : Fin n → (X ⟶ J.blowup)}

theorem radical_below {D : Y.IdealSheafData} (p : X ⟶ Y)
    [QuasiCompact p] [AlgebraicGeometry.IsReduced X] (h : D ≤ p.ker) :
    D.radical ≤ p.ker := by
  rw [← vanishingIdeal_support]
  apply vanishingIdeal_le_ker_of_range_subset
  have r : Set.range p ⊆ (p.ker.support : Set Y) := by
    rw [Scheme.Hom.support_ker]
    exact subset_closure
  exact r.trans (support_antitone h)

theorem radical_pieces {α : Type*} [AlgebraicGeometry.IsReduced X]
    (p : α → (X ⟶ Y)) [∀ j, QuasiCompact (p j)] :
    (⨅ j, (p j).ker).radical = ⨅ j, (p j).ker :=
  le_antisymm (le_iInf fun j => radical_below _ (iInf_le _ j)) (le_radical _)

theorem lines_reduced (K : Type u) [Field K] :
    AlgebraicGeometry.IsReduced (ProjCoordinates.space K 1) := by
  refine @AlgebraicGeometry.IsReduced.of_openCover _ (ProjCoordinates.cover K 1) ?_
  intro i
  change AlgebraicGeometry.IsReduced (SpecOf (MvPolynomial (Fin 1) K))
  unfold SpecOf
  infer_instance

end
end EPI.Incidence.Coble.RulingPoint
