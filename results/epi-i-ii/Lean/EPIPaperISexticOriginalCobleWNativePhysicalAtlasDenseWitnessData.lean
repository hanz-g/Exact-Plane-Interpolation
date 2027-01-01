import EPIPaperISexticOriginalCobleWNativePhysicalAtlas
import EPIPaperISexticOriginalCobleWNativePhysicalCellEdgePointwise
import EPIActualNativeFrameScalarDenseDetection

/-! A single nonempty original physical overlap with the exact named
scalar determines the transition on the entire actual edge after both
target frames have been glued. Therefore the original off-A atlas is
not required to redo the ratio calculation: actual local frame
agreement and integrality suffice. Empty edges cause no issue since
the result is a pointwise physical-edge readback. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules TopologicalSpace
open EPI.ActualOpenDualFrame EPI.ActualNativeLaurentChartReadback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u w
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K)) (d : ℕ)
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
private abbrev H (p p' : Cell.{u}) := C K v p_z p⊓C K v p_z p'
private abbrev E (S : OriginalCobleWNativePhysicalAtlas.{u,w} K v p_z d)
    (p : Cell.{u}) (i : S.ι p) := originalCobleWNativePhysicalCellFrame K v p_z d p (S.L p i)
/-- The native witness is a proposition: actual atlas indices,
the very same nonempty physical overlap, and the literal frame scalar.
No heavy dependent record projections are generated. -/
def OriginalCobleWNativePhysicalEdgeWitness
    (S : OriginalCobleWNativePhysicalAtlas.{u,w} K v p_z d) (p p' : Cell.{u})
    (a : Γ((H K v p_z p p').toScheme,⊤)) : Prop :=
    ∃ (i : S.ι p) (j : S.ι p') (T : (W K v).Opens)
      (h₀ : T≤(S.L p i).physical) (h₁ : T≤(S.L p' j).physical),
      (T : Set (W K v)).Nonempty ∧
      (restrictNativeFrame (B K v d) (homOfLE h₁) (E K v p_z d S p' j)).hom =
        (O T.toScheme).globalSectionsSmul
          (((W K v).homOfLE (le_inf (h₀.trans (S.L p i).inCell) (h₁.trans (S.L p' j).inCell))).appTop a) ≫
          (restrictNativeFrame (B K v d) (homOfLE h₀) (E K v p_z d S p i)).hom
end EPIPaperISexticProj.E0AlgebraicSpecialization
