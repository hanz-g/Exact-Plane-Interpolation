import EPIActualNativeLinearHomFrame
import EPIActualNativeLinearHomGlobalSections
import EPIActualNativeDenseFrame

/-! Genuine restriction of maps between locally framed modules on an
integral scheme is injective on every nonempty open. This is independent
of field coordinates and particular rank-one geometry. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualNativeDenseFrame
open scoped AlgebraicGeometry

namespace EPI.ActualNativeHomDenseRestriction
universe u
variable {X : Scheme.{u}} [IsIntegral X]

theorem actual_native_Hom_restriction_injective (A B : X.Modules)
    (hA : HasNativeCofinalFrames A) (hB : HasNativeCofinalFrames B)
    (U : X.Opens) (hU : (U : Set X).Nonempty) :
    Function.Injective (fun a : A ⟶ B => (restrictFunctor U.ι).map a) := by
  let H := nativeLinearHomModuleSheaf A B
  let P (D : X.Opens) : Prop := ∀ h : D ≤ ⊤,
    Function.Injective (H.presheaf.map (homOfLE h).op)
  have hP : P (⊤ ⊓ U) := fun _ =>
    restriction_injective_to_dense_open H (nativeLinearHom_hasNativeCofinalFrames A B hA hB) U ⊤ hU
  have hI := (show P U from (top_inf_eq U) ▸ hP) le_top
  let E := nativeGlobalLinearHomSectionsEquiv A B
  let C := nativeLinearHomModuleSectionsEquiv A B U
  intro a b h
  apply E.injective
  apply hI
  apply C.injective
  exact (nativeGlobalLinearHomSectionsEquiv_restrict A B a U).trans
    (h.trans (nativeGlobalLinearHomSectionsEquiv_restrict A B b U).symm)

end EPI.ActualNativeHomDenseRestriction
