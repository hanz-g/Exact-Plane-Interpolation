import EPIPaperISexticOriginalCobleDVRSecondActualEiWeightedGeneratorOverlap

/-! Compare the chosen cofinal weighted framed chart with any actual
ambient affine open carrying the same two ideal generators. The
ambient open need not itself already carry the entire residue-chart
structure. Unit factors follow from exact actual principal ideals. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.IdealSheafData
open EPI.ActualRegularPrincipalClosedAffine EPIPaperI.CobleWeightedActualCoefficientClasses
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev J := originalCobleDVRSecondPulledFirstExceptionalIdeal K v
private abbrev V := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev C (i : Fin 10) := OriginalCobleActualEiWeightedChart K v i

theorem original_coble_actual_Ei_weighted_generators_compare_ambient
    (i : Fin 10) (r : C K v i) (U : (Y K v).affineOpens)
    (h : r.A.val ≤ U.val) (a b : Γ(Y K v,U.val))
    (ha : (J K v).ideal U = Ideal.span {a})
    (hb : (V K v).ideal U = Ideal.span {b}) :
    ∃ α γ : (Γ(Y K v,r.A.val))ˣ,
      (Y K v).presheaf.map (homOfLE h).op a = (↑α : Γ(Y K v,r.A.val))*r.radius ∧
      (Y K v).presheaf.map (homOfLE h).op b = (↑γ : Γ(Y K v,r.A.val))*r.oldEquation := by
  let f := (Y K v).presheaf.map (homOfLE h).op
  have hU : (J K v).ideal r.A = Ideal.span (Set.singleton (f a)) :=
    ((J K v).map_ideal h).symm.trans ((congrArg (Ideal.map f.hom) ha).trans
      ((Ideal.map_span f.hom _).trans (congrArg Ideal.span Set.image_singleton)))
  have hV : (V K v).ideal r.A = Ideal.span (Set.singleton (f b)) :=
    ((V K v).map_ideal h).symm.trans ((congrArg (Ideal.map f.hom) hb).trans
      ((Ideal.map_span f.hom _).trans (congrArg Ideal.span Set.image_singleton)))
  have hReg : IsRegular r.radius :=
    affine_generator_regular_of_regular_principal_atlas (J K v)
      (original_coble_actual_second_pulled_first_exceptional_regular_principal K v)
      r.A r.radius r.radius_ideal
  obtain ⟨α,hα,he⟩ := regular_equal_principal_generators_unit_ratio
    r.radius (f a) hReg.left (hU.symm.trans r.radius_ideal)
  obtain ⟨γ,hγ,hf⟩ := regular_equal_principal_generators_unit_ratio
    r.oldEquation (f b) r.old_regular.left (hV.symm.trans r.old_ideal)
  obtain ⟨α',hα'⟩ := hα
  obtain ⟨γ',hγ'⟩ := hγ
  exact ⟨α',γ',hα'.symm ▸ he,hγ'.symm ▸ hf⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
