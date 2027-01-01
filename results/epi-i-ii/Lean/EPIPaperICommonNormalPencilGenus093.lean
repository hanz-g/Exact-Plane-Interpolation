import EPIPaperICommonNefIntegralAdjunction
import EPIPaperICommonLiftBuildAtlas
import EPIMarkedNormalRank
import EPI.NormalTangent
import EPINormalCurveDimension
import EPIPaperIEulerTwoLines
import TauCeti.AlgebraicGeometry.Curves.Genus.Zero

/-! Paper I, Section 2. An irreducible sextic double at the ten marked points gives an integral
curve of arithmetic genus zero and an actual parametrization. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal Hartogs ProjectiveMarks
open BlowBase BlowCenter CentreCohomology
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame
open TwoWeights.Lattice
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix EPI.PolynomialJet
open scoped AlgebraicGeometry
attribute [local instance] Hartogs.over overClosed MvPolynomial.gradedAlgebra
universe u
variable {K : Type u} [Field K] {v : Ten → K × K}

section
/-! Dimension and arithmetic genus of the actual hypersurface on the ten-point blow-up. -/
variable (d : Function.Injective v) (C : Realized K (strict v J))
include d

theorem is_curve [IsIntegral C.ideal.subscheme] : C.ideal.subscheme.IsCurveOver K := by
  have : (Surface (coordinates v)).IsProjectiveOver K := projective (coordinates v)
  let _ : C.ideal.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have := Scheme.IsProjectiveOver.of_isClosedImmersion K C.ideal.subschemeι
  refine Scheme.isCurveOver_iff.mpr ⟨inferInstance,inferInstance,le_antisymm
    (C.cartier.topologicalKrullDim_subscheme_le (d:=1) (dimension (separate d)).le) ?_⟩
  by_contra! h
  have hq : (strict v J).IsQuasicoherent :=
    inferInstanceAs (bundle _ C.frames).obj.IsQuasicoherent
  have hs : Subsingleton C.group := by
    apply (Scheme.Modules.subsingleton_cohomology_congr C.iso 1).mp
    apply Scheme.Modules.subsingleton_cohomology_of_topologicalKrullDim_lt K
    simpa using h
  obtain ⟨a⟩ := normal_coker d J C
  have r := coker_rank v J (by decide)
  rw [← a.finrank_eq,Module.finrank_zero_of_subsingleton,j_rows,
    show BiranII.tri (J.1.toNat+1) = 28 by decide] at r
  omega

theorem genus_zero [IsAlgClosed K] [hC : IsIntegral C.ideal.subscheme] :
    GeometricNef.curveGenus K C.ideal.subscheme = 0 := by
  have q := @GeometricNef.adjunction K _ v d J C.ideal _ hC C.cartier
    ((equation_class d C).trans (signed_of_nonneg d (A:=J) (by simp [Nonnegative,J])).symm)
  have h : TwoWeights.euler (-J) = 0 := by simp [TwoWeights.euler,Coble.norm,Kdot,pair,J,canonical]
  rw [h] at q
  exact_mod_cast q.symm
end

section
/-! Construct a parametrization over the ground field by adjunction. -/
open EPI.Incidence.Coble.ProjCoordinates (graded ground)
open TauCeti.AlgebraicGeometry (projectiveLine)
open EPI.Incidence.Coble.CurveEuler (standard standard_ground)
variable [IsAlgClosed K] [Infinite K] {f : EPIOneMarkedRees.R K}

theorem parametrized (d : Function.Injective v) (s : Actual v J f) (p : Prime f)
    (C : Realized K (strict v J)) :
    ∃ e : Proj (graded K 1) ≅ C.ideal.subscheme,
      e.hom ≫ (C.ideal.subscheme ↘ Spec (.of K)) = ground K 1 := by
  let _ : IsIntegral C.ideal.subscheme := TwoWeights.Lift.integral_actual d s C p
  let _ := is_curve d C
  obtain ⟨r,hr⟩ := (Scheme.finrank_cohomology_one_trivial_eq_zero_iff_exists_iso_projectiveLine
    (k:=K) (X:=C.ideal.subscheme)).mp (genus_zero d C)
  have hc : r.hom ≫ (projectiveLine K ↘ Spec (.of K)) = C.ideal.subscheme ↘ Spec (.of K) :=
    hr.1
  exact ⟨standard K ≪≫ r.symm, by
    rw [Iso.trans_hom,Iso.symm_hom,Category.assoc,← hc,r.inv_hom_id_assoc,standard_ground]⟩
end

end
end EPI.Incidence.Coble.NormalPencil
