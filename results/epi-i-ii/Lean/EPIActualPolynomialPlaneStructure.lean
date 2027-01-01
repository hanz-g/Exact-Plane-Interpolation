import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import EPIPaperICriticalOriginalProjectivePlaneProper
import EPIPaperICriticalProperRelativeProjectiveX0Affine
import BiranIIOriginalTauFirstPlaneLabels

/-! The actual polynomial plane is smooth of relative dimension two.
The already verified X0 affine parameterization is transported to the
three literal standard opens by the original degree-preserving label
permutations. The original tau-first labelled plane uses the same
structural projection via the verified projective isomorphism. -/
namespace EPI.ActualPolynomialPlaneStructure
open AlgebraicGeometry CategoryTheory
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open EPIPaperI.CriticalOriginalProjectivePlaneProper
open BiranII.OriginalLabelledProjectiveSpace BiranII.OriginalTauFirstPlaneLabels
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R]
local notation "G" => (MvPolynomial.homogeneousSubmodule (Fin 3) R)
local notation "H" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) R)

private theorem affine_polynomial_plane_scalar_smooth :
    SmoothOfRelativeDimension 2
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 2)]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  simp_rw [ConcreteCategory.hom_ofHom, ← MvPolynomial.algebraMap_eq,
    RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial_fin

theorem actual_polynomial_plane_fin3_smooth :
    SmoothOfRelativeDimension 2 (Proj.toSpecCoeff (R := R) G) := by
  have hRing : HasRingHomProperty (@SmoothOfRelativeDimension.{u} 2)
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 2)) := inferInstance
  have hLocal : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 2) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 2)
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 2)) hRing
  let U (i : Fin 3) := Proj.basicOpen G (MvPolynomial.X i)
  have hcov : (⨆ i, U i) = ⊤ :=
    Proj.iSup_basicOpen_eq_top G MvPolynomial.X (MvPolynomial.irrelevant_eq_span_X (Fin 3) R).le
  apply @IsZariskiLocalAtSource.of_iSup_eq_top (@SmoothOfRelativeDimension.{u} 2)
    hLocal _ _ _ _ U hcov
  intro i
  let a := labelledProjectiveIso R (Equiv.swap (0 : Fin 3) i)
  let f := xZeroParameterization R ≫ a.hom
  let _ : IsOpenImmersion (xZeroParameterization R) := xZeroParameterization_isOpenImmersion R
  let _ : IsOpenImmersion f := by dsimp only [f]; infer_instance
  have hpre : a.hom ⁻¹ᵁ U i = U 0 := by
    simpa only [a,U,Equiv.swap_apply_left] using
      labelled_projective_iso_preimage R (Equiv.swap (0 : Fin 3) i) (0 : Fin 3)
  have hzero : (xZeroParameterization R).opensRange = U 0 := by
    apply TopologicalSpace.Opens.ext
    change Set.range (xZeroParameterization R) = (U 0 : Set ↥(Proj G))
    rw [← projectiveXZeroAffineIso_hom_over_actual_plane]
    exact congrArg (fun V : (Proj G).Opens => (V : Set ↥(Proj G)))
      ((Scheme.Hom.opensRange_comp_of_isIso (projectiveXZeroAffineIso R).hom
        (XZeroOpen R).ι).trans (Scheme.Opens.opensRange_ι (XZeroOpen R)))
  have hf : f.opensRange = U i := by
    calc
      _ = a.hom ''ᵁ (xZeroParameterization R).opensRange :=
        Scheme.Hom.opensRange_comp _ _
      _ = a.hom ''ᵁ U 0 := congrArg (a.hom ''ᵁ ·) hzero
      _ = a.hom ''ᵁ (a.hom ⁻¹ᵁ U i) := congrArg (a.hom ''ᵁ ·) hpre.symm
      _ = a.hom.opensRange ⊓ U i := a.hom.image_preimage_eq_opensRange_inf _
      _ = U i := by rw [Scheme.Hom.opensRange_of_isIso,top_inf_eq]
  have hr : Set.range f = Set.range (U i).ι := by
    exact congrArg (fun V : (Proj G).Opens => (V : Set ↥(Proj G)))
      (hf.trans (Scheme.Opens.opensRange_ι (U i)).symm)
  let e := IsOpenImmersion.isoOfRangeEq f (U i).ι hr
  have he : e.hom ≫ (U i).ι = f :=
    IsOpenImmersion.isoOfRangeEq_hom_fac f (U i).ι hr
  have hcomp : f ≫ Proj.toSpecCoeff (R := R) G =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R)) := by
    change (xZeroParameterization R ≫ a.hom) ≫ Proj.toSpecCoeff (R := R) G = _
    calc
      _ = xZeroParameterization R ≫ (a.hom ≫ Proj.toSpecCoeff (R := R) G) :=
        Category.assoc _ _ _
      _ = xZeroParameterization R ≫ Proj.toSpecCoeff (R := R) G :=
        congrArg (xZeroParameterization R ≫ ·)
          (labelled_projective_iso_over_ground R (Equiv.swap (0 : Fin 3) i))
      _ = _ := xZeroParameterization_over_base R
  have hs : SmoothOfRelativeDimension 2
      (e.hom ≫ ((U i).ι ≫ Proj.toSpecCoeff (R := R) G)) := by
    rw [← Category.assoc,he,hcomp]
    exact affine_polynomial_plane_scalar_smooth R
  exact (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension.{u} 2)
    (hP := hLocal.toRespects) e.hom ((U i).ι ≫ Proj.toSpecCoeff (R := R) G)).mp hs

theorem actual_polynomial_plane_smooth :
    SmoothOfRelativeDimension 2 (Proj.toSpecCoeff (R := R) H) := by
  have hRing : HasRingHomProperty (@SmoothOfRelativeDimension.{u} 2)
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 2)) := inferInstance
  have hLocal : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 2) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 2)
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 2)) hRing
  rw [← tau_first_plane_iso_over_ground R]
  exact (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension.{u} 2)
    (hP := hLocal.toRespects) (tauFirstPlaneIso R).hom (Proj.toSpecCoeff (R := R) G)).mpr
    (actual_polynomial_plane_fin3_smooth R)

theorem actual_polynomial_plane_proper :
    IsProper (Proj.toSpecCoeff (R := R) H) := by
  rw [← tau_first_plane_iso_over_ground R]
  exact (MorphismProperty.cancel_left_of_respectsIso (@IsProper)
    (tauFirstPlaneIso R).hom (Proj.toSpecCoeff (R := R) G)).mpr
    (original_projective_plane_to_coefficient_isProper R)

theorem actual_polynomial_plane_separated :
    IsSeparated (Proj.toSpecCoeff (R := R) H) := by
  let _ : IsProper (Proj.toSpecCoeff (R := R) H) := actual_polynomial_plane_proper R
  infer_instance

end
end EPI.ActualPolynomialPlaneStructure
