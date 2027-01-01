import EPISharedHomogeneousIdealCharts

/-! The literal homogeneous equation of the original first marked sextic
gives its native ideal line O(-6), with exactly the original inclusion.
This uses every original polynomial chart and the actual dehomogenized
equation in Hypersurface.restrict, not a new choice of divisor. -/
namespace EPI.Incidence.Coble.FirstNormalNativeLine
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite MvPolynomial HomogeneousLocalization TopologicalSpace
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open AlgebraicGeometry.Scheme.IdealSheafData EPI.ProjNegativeHomogeneousMultiplication
open scoped AlgebraicGeometry
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]
private abbrev G := graded K 2
private abbrev P := space K 2
private abbrev S := SpecOf (MvPolynomial (Fin 2) K)
private abbrev j (i : Fin 3) : S K ⟶ P K := inclusion K i
private abbrev U (i : Fin 3) : (P K).affineOpens :=
  ⟨j K i ''ᵁ ⊤,(isAffineOpen_top (S K)).image_of_isOpenImmersion (j K i)⟩
private theorem U_eq (i : Fin 3) : (U K i).val = Proj.basicOpen (G K) (X i) :=
  (j K i).image_top_eq_opensRange.trans (inclusion_range K i)
variable {d : ℕ} {F : MvPolynomial (Fin 3) K}
private theorem grade_mem (hF : F.IsHomogeneous d) : F ∈ G K d := (mem_homogeneousSubmodule _ _).mpr hF
private def fraction (hF : F.IsHomogeneous d) (i : Fin 3) : LocalizationAt K i :=
  Away.mk (G K) (lin K i) d F
    (by simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using grade_mem K hF)
private abbrev chartCoeff (hF : F.IsHomogeneous d) (i : Fin 3) : Γ(P K,(U K i).val) :=
  (P K).presheaf.map (homOfLE (U_eq K i).le).op
    (Proj.awayToSection (G K) (X i) (fraction K hF i))

theorem actual_original_first_homogeneous_chart_coefficient (hF : F.IsHomogeneous d) (i : Fin 3) :
    ((j K i).appIso ⊤).hom (chartCoeff K hF i) =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 2) K))).inv
        (Hypersurface.equation F i) :=
  EPI.Incidence.Coble.FirstNormalCharts.chart_coefficient K hF i

theorem actual_original_first_homogeneous_chart_principal_regular
    (hF : F.IsHomogeneous d) (hne : F ≠ 0) (i : Fin 3) :
    (Hypersurface.ideal hF).ideal (U K i) =
      Ideal.span (Set.singleton (chartCoeff K hF i)) ∧
      IsSMulRegular Γ(P K,(U K i).val) (chartCoeff K hF i) :=
  EPI.Incidence.Coble.FirstNormalCharts.chart_principal_regular K hF hne i

theorem actual_original_first_homogeneous_ideal_is_negative_twist
    (hF : F.IsHomogeneous d) (hne : F ≠ 0) :
    ∃ e : Proj.twistingSheaf (G K) (-(d : ℤ)) ≅ (Hypersurface.ideal hF).sheaf,
      e.hom ≫ (Hypersurface.ideal hF).sheafι =
        negativeHomogeneousMultiplication (G K) F (grade_mem K hF) :=
  EPI.Incidence.Coble.FirstNormalCharts.ideal_is_negative_twist K hF hne

end
end EPI.Incidence.Coble.FirstNormalNativeLine
