import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections

/-! The actual affine chart of a native projective bundle is the
Proj of the symmetric algebra of the actual sections of its module.
The coefficient projection agrees under the genuine graded-ring
isomorphism. A basis gives the relative smoothness on this same
restricted morphism. This is the chart step for the actual
Hirzebruch ruling, not a supplied projective-space chart. -/
namespace BiranII.NativeProjectiveBundleAffineChart
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_projective_bundle_affine_chart
    {P : Scheme.{u}} (F : QuasicoherentSheaf P)
    (U : P.Opens) (hU : IsAffineOpen U)
    {ι : Type v} [Finite ι]
    (b : Module.Basis ι Γ(P,U) ((Scheme.Modules.sectionsFunctor U).obj F.obj)) :
    let A := ((gradedSymmetricAlgebra P).obj F).obj
    let R := Γ(P,U)
    let V := (Scheme.Modules.sectionsFunctor U).obj F.obj
    let G := TauCeti.SymmetricAlgebra.homogeneousSubmodule R V
    ∃ e : Proj (A.gradedSectionsGrading U) ≅ Proj G,
      e.hom ≫ TauCeti.SymmetricAlgebra.projToSpec R V =
        Proj.toSpecCoeff (A.gradedSectionsGrading U) ∧
      SmoothOfRelativeDimension (Nat.card ι - 1)
        ((projectiveBundle.projection P F.obj) ∣_ U) := by
  intro A R V G
  let φ := gradedSymmetricAlgebraSectionsGradedHom F hU
  let ψ := gradedSymmetricAlgebraSectionsGradedHomInv F hU
  have hφψ : Function.RightInverse ψ φ :=
    (gradedSymmetricAlgebraSectionsEquiv F hU).apply_symm_apply
  have hψφ : Function.LeftInverse ψ φ :=
    (gradedSymmetricAlgebraSectionsEquiv F hU).symm_apply_apply
  let e : Proj (A.gradedSectionsGrading U) ≅ Proj G := Proj.mapIso φ ψ hφψ hψφ
  have hOver : e.hom ≫ TauCeti.SymmetricAlgebra.projToSpec R V =
      Proj.toSpecCoeff (A.gradedSectionsGrading U) :=
    Proj.map_toSpecCoeff G φ _ (gradedSymmetricAlgebraSectionsGradedHom_algebraMap F hU)
  have hSym : SmoothOfRelativeDimension (Nat.card ι - 1)
      (TauCeti.SymmetricAlgebra.projToSpec R V) :=
    TauCeti.SymmetricAlgebra.smoothOfRelativeDimension_projToSpec R b
  have hRing : HasRingHomProperty (@SmoothOfRelativeDimension.{u} (Nat.card ι - 1))
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (Nat.card ι - 1))) :=
    inferInstance
  have hLocal : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} (Nat.card ι - 1)) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} (Nat.card ι - 1))
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (Nat.card ι - 1))) hRing
  have hChart : SmoothOfRelativeDimension (Nat.card ι - 1)
      (Proj.toSpecCoeff (A.gradedSectionsGrading U)) := by
    rw [← hOver]
    exact (MorphismProperty.cancel_left_of_respectsIso
      (@SmoothOfRelativeDimension.{u} (Nat.card ι - 1))
      (hP := hLocal.toRespects) e.hom (TauCeti.SymmetricAlgebra.projToSpec R V)).mpr hSym
  refine ⟨e,hOver,?_⟩
  change SmoothOfRelativeDimension (Nat.card ι - 1) (A.relativeProjToBase ∣_ U)
  let _ : (MorphismProperty.RespectsIso
      (@SmoothOfRelativeDimension.{u} (Nat.card ι - 1))) := hLocal.toRespects
  exact (A.relativeProjToBase_morphismRestrict_iff
    (@SmoothOfRelativeDimension.{u} (Nat.card ι - 1)) hU).mpr hChart

end
end BiranII.NativeProjectiveBundleAffineChart
