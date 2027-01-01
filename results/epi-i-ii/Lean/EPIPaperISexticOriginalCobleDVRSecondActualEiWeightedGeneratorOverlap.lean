import EPIPaperISexticOriginalCobleDVRSecondActualEiWeightedResidueRestriction
import EPIPaperISexticOriginalCobleDVRSecondPulledFirstExceptionalRegularAtlas
import EPIPaperICobleWeightedNativeRestrictionOverlap

/-! On a smaller original weighted chart, each original chosen
generator differs from its literal affine restriction by a unit.
The two unit factors are independent; this is not the special
weighted (r,r²) seam transformation. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.IdealSheafData
open EPI.ActualRegularPrincipalClosedAffine
open EPIPaperI.CobleWeightedActualCoefficientClasses
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev J := originalCobleDVRSecondPulledFirstExceptionalIdeal K v
private abbrev V := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev C (i : Fin 10) := OriginalCobleActualEiWeightedChart K v i

theorem original_coble_actual_Ei_weighted_restriction_generators_are_unit_multiples
    (i : Fin 10) (r s : C K v i) (h : r.A.val ≤ s.A.val) :
    ∃ alpha gamma : Γ(Y K v,r.A.val), IsUnit alpha ∧ IsUnit gamma ∧
      (Y K v).presheaf.map (homOfLE h).op s.radius = alpha * r.radius ∧
      (Y K v).presheaf.map (homOfLE h).op s.oldEquation = gamma * r.oldEquation := by
  let f := (Y K v).presheaf.map (homOfLE h).op
  have hU : (J K v).ideal r.A = Ideal.span (Set.singleton (f s.radius)) :=
    ((J K v).map_ideal h).symm.trans ((congrArg (Ideal.map f.hom) s.radius_ideal).trans
      ((Ideal.map_span f.hom _).trans (congrArg Ideal.span Set.image_singleton)))
  have hV : (V K v).ideal r.A = Ideal.span (Set.singleton (f s.oldEquation)) :=
    ((V K v).map_ideal h).symm.trans ((congrArg (Ideal.map f.hom) s.old_ideal).trans
      ((Ideal.map_span f.hom _).trans (congrArg Ideal.span Set.image_singleton)))
  have hReg : IsRegular r.radius :=
    affine_generator_regular_of_regular_principal_atlas (J K v)
      (original_coble_actual_second_pulled_first_exceptional_regular_principal K v)
      r.A r.radius r.radius_ideal
  obtain ⟨alpha,ha,he⟩ := regular_equal_principal_generators_unit_ratio
    r.radius (f s.radius) hReg.left (hU.symm.trans r.radius_ideal)
  obtain ⟨gamma,hg,hf⟩ := regular_equal_principal_generators_unit_ratio
    r.oldEquation (f s.oldEquation) r.old_regular.left (hV.symm.trans r.old_ideal)
  exact ⟨alpha,gamma,ha,hg,he,hf⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
