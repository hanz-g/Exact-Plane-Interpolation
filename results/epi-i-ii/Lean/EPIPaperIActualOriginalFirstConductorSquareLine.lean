import EPISharedHomogeneousIdealCharts
import EPI.ImageInverse

/-! The native binary homogeneous hypersurface ideal line on the original normalization target
P¹. We use the exact chart calculation on the original plane, now on the two binary charts, and
specialize to the literal square of the same twenty-branch conductor. No assertion that this
ideal is already the pullback of the old marked center is made. -/
namespace EPI.Incidence.Coble.FirstNormalNativeConductor
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite MvPolynomial HomogeneousLocalization TopologicalSpace
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
open AlgebraicGeometry.Scheme.IdealSheafData EPI.ProjNegativeHomogeneousMultiplication
open scoped AlgebraicGeometry
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]
private abbrev G := graded K 1
private abbrev P := space K 1
private abbrev S := SpecOf (MvPolynomial (Fin 1) K)
private abbrev j (i : Fin 2) : S K ⟶ P K := inclusion K i
private abbrev U (i : Fin 2) : (P K).affineOpens :=
  ⟨j K i ''ᵁ ⊤,(isAffineOpen_top (S K)).image_of_isOpenImmersion (j K i)⟩
private theorem U_eq (i : Fin 2) : (U K i).val = Proj.basicOpen (G K) (X i) :=
  (j K i).image_top_eq_opensRange.trans (inclusion_range K i)
variable {d : ℕ} {F : MvPolynomial (Fin 2) K}
private theorem grade_mem (hF : F.IsHomogeneous d) : F ∈ G K d := (mem_homogeneousSubmodule _ _).mpr hF
private def fraction (hF : F.IsHomogeneous d) (i : Fin 2) : LocalizationAt K i :=
  Away.mk (G K) (lin K i) d F
    (by simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using grade_mem K hF)
private abbrev chartCoeff (hF : F.IsHomogeneous d) (i : Fin 2) : Γ(P K,(U K i).val) :=
  (P K).presheaf.map (homOfLE (U_eq K i).le).op
    (Proj.awayToSection (G K) (X i) (fraction K hF i))

theorem actual_original_first_binary_homogeneous_chart_coefficient (hF : F.IsHomogeneous d) (i : Fin 2) :
    ((j K i).appIso ⊤).hom (chartCoeff K hF i) =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) K))).inv
        (Hypersurface.equation F i) :=
  EPI.Incidence.Coble.FirstNormalCharts.chart_coefficient K hF i

theorem actual_original_first_binary_homogeneous_chart_principal_regular
    (hF : F.IsHomogeneous d) (hne : F ≠ 0) (i : Fin 2) :
    (Hypersurface.ideal hF).ideal (U K i) =
      Ideal.span (Set.singleton (chartCoeff K hF i)) ∧
      IsSMulRegular Γ(P K,(U K i).val) (chartCoeff K hF i) :=
  EPI.Incidence.Coble.FirstNormalCharts.chart_principal_regular K hF hne i

theorem actual_original_first_binary_homogeneous_ideal_is_negative_twist
    (hF : F.IsHomogeneous d) (hne : F ≠ 0) :
    ∃ e : Proj.twistingSheaf (G K) (-(d : ℤ)) ≅ (Hypersurface.ideal hF).sheaf,
      e.hom ≫ (Hypersurface.ideal hF).sheafι =
        negativeHomogeneousMultiplication (G K) F (grade_mem K hF) :=
  EPI.Incidence.Coble.FirstNormalCharts.ideal_is_negative_twist K hF hne

theorem actual_original_first_conductor_square_hom
    (e : FieldOfDefinition →+* K) :
    (EPI.Incidence.Image.conductor (Marked.point e) ^ 2).IsHomogeneous 40 := by
  rw [pow_two]
  exact (EPI.Incidence.Image.conductor_hom (Marked.point e)).mul
    (EPI.Incidence.Image.conductor_hom (Marked.point e))

abbrev originalFirstConductorSquareIdeal (e : FieldOfDefinition →+* K) :
    (space K 1).IdealSheafData :=
  Hypersurface.ideal (actual_original_first_conductor_square_hom K e)

/-- The literal conductor-square ideal on the actual normalized binary
plane is Cartier. This says nothing yet about the pullback of a mark. -/
theorem actual_original_first_conductor_square_cartier
    (e : FieldOfDefinition →+* K) :
    (originalFirstConductorSquareIdeal K e).IsEffectiveCartier := by
  intro x
  have hcover : (⨆ i : Fin 2, Proj.basicOpen (G K) (X i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (G K) X (irrelevant_eq_span_X (Fin 2) K).le
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hcover.ge (Opens.mem_top x))
  obtain ⟨hI,ha⟩ :=
    actual_original_first_binary_homogeneous_chart_principal_regular K
      (actual_original_first_conductor_square_hom K e)
      (pow_ne_zero 2 (EPI.Incidence.Image.conductor_ne (Marked.opens e))) i
  exact ⟨U K i,(U_eq K i).symm ▸ hi,_,ha,hI⟩

theorem actual_original_first_conductor_square_line
    (e : FieldOfDefinition →+* K) :
    ∃ a : Proj.twistingSheaf (G K) (-40) ≅ (originalFirstConductorSquareIdeal K e).sheaf,
      a.hom ≫ (originalFirstConductorSquareIdeal K e).sheafι =
        negativeHomogeneousMultiplication (G K)
          (EPI.Incidence.Image.conductor (Marked.point e) ^ 2)
          (grade_mem K (actual_original_first_conductor_square_hom K e)) :=
  actual_original_first_binary_homogeneous_ideal_is_negative_twist K
    (actual_original_first_conductor_square_hom K e)
    (pow_ne_zero 2 (EPI.Incidence.Image.conductor_ne (Marked.opens e)))

end
end EPI.Incidence.Coble.FirstNormalNativeConductor
