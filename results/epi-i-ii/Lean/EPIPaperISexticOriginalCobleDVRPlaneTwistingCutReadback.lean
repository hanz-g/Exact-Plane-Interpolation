import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Functor
import EPIThinProjTwistLocalFrame
import EPIPaperISexticOriginalCobleDVRPlaneCartesian

/-! Official native O(n) coefficient-cut morphism on the same
original plane and its readback on positive homogeneous sections.
The conversion to the checked thin frame is a single-ring lemma. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.Proj
universe u
variable {A : Type u} {σ : Type*}
variable [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable {G : ℕ → σ} [GradedRing G]

/-- On the same true chart, the displayed nonnegative thin frame is
the genuine section of the indicated homogeneous power. -/
theorem epiThinChartGenerator_nat_eq_toTwistingSheaf
    (n : ℕ) (s : A) (hs : s ∈ G 1) (U : (Proj G).Opens) (hU : U ≤ basicOpen G s) :
    twistingSheaf.epiThinChartGenerator (𝒜 := G) (n : ℤ) s hs U hU =
      toTwistingSheaf G (rfl : (n : ℤ) = (n : ℤ)) U
        ⟨s^n, by simpa using SetLike.pow_mem_graded n hs⟩ := by
  unfold twistingSheaf.epiThinChartGenerator
  rw [toTwistingSheaf_eq_const]
  apply twistingSheaf.const_ext
  have h₀ : (-(n : ℤ)).toNat = 0 := by omega
  have h₁ : (n : ℤ).toNat = n := by omega
  simp only [h₀,h₁,pow_zero,one_mul]

end AlgebraicGeometry.Proj

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K]
local notation "G" => originalCobleDVRPlaneGrading K
local notation "H" => EPIPaperI.ActualPlaneChartZero.grade K
local notation "p" => originalCobleDVRPlaneGradedCut K
local notation "f" => originalCobleDVRPlaneCut K

theorem originalCut_irrelevant :
    HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map p :=
  HomogeneousIdeal.irrelevant_le_map_of_surjective p
    (MvPolynomial.map_surjective (σ := Fin 3) (PowerSeries.constantCoeff (R := K))
      PowerSeries.constantCoeff_surj)

/-- The official map on the actual original coefficient fibre. -/
def originalCobleDVRPlaneTwistingCutPush (n : ℤ) :
    Proj.twistingSheaf G n ⟶ (pushforward f).obj (Proj.twistingSheaf H n) :=
  Proj.twistingSheafMap p (originalCut_irrelevant K) n

/-- Its adjoint, using the actual original coefficient cut throughout. -/
def originalCobleDVRPlaneTwistingCut (n : ℤ) :
    (pullback f).obj (Proj.twistingSheaf G n) ⟶ Proj.twistingSheaf H n :=
  ((pullbackPushforwardAdjunction f).homEquiv _ _).symm
    (originalCobleDVRPlaneTwistingCutPush K n)

theorem originalCobleDVRPlaneTwistingCutPush_homogeneous_section
    (n : ℕ) (U : (Proj G).Opens) (s : G n) :
    Scheme.Modules.Hom.app (X := Proj G) (originalCobleDVRPlaneTwistingCutPush K (n : ℤ)) U
        (Proj.toTwistingSheaf G (rfl : (n : ℤ) = (n : ℤ)) U s) =
      Proj.toTwistingSheaf H (rfl : (n : ℤ) = (n : ℤ)) (f ⁻¹ᵁ U)
        ⟨p s, Graded.map_mem (originalCobleDVRPlaneGradedCut K) s.property⟩ :=
  Proj.twistingSheafMap_app_toTwistingSheaf p (originalCut_irrelevant K) U
    (rfl : (n : ℤ) = (n : ℤ)) s

theorem originalCobleDVRPlaneTwistingCut_unit_comp (n : ℤ) :
    (pullbackPushforwardAdjunction f).unit.app (Proj.twistingSheaf G n) ≫
      (pushforward f).map (originalCobleDVRPlaneTwistingCut K n) =
        originalCobleDVRPlaneTwistingCutPush K n := by
  let adj := pullbackPushforwardAdjunction f
  let M := Proj.twistingSheaf G n
  let N := Proj.twistingSheaf H n
  let b := originalCobleDVRPlaneTwistingCutPush K n
  let e := adj.homEquiv M N
  have h : e (e.symm b) = adj.unit.app M ≫ (pushforward f).map (e.symm b) :=
    Adjunction.homEquiv_unit ..
  exact h.symm.trans (e.apply_symm_apply b)

end EPIPaperISexticProj.E0AlgebraicSpecialization
