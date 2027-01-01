import BiranIIOriginalPlaneActualPicardGenerator
import BiranIIOriginalFiniteTwoStageTotalClassEulerFamily
import BiranIIOriginalPlaneNonnegativeEulerInputs
import EPISharedNativeOriginalSignedPlaneHigherZero
import EPIOrdinaryProjective
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Bilinear
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-! II, Proposition 4.3. Actual original Fin3 plane base of the finite
total-transform induction. The genuine hyperplane class generates
the Picard group, has square one in the actual Chow pairing, and
every invertible representative of its d-th signed power has H²=0
for d≥-2. Nothing is assumed about the cohomology of that representative. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.CriticalOriginalProjectivePlaneProper
open BiranII.OriginalPlaneActualPicardGenerator
open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
open BiranII.OriginalPlaneNonnegativeEulerInputs BiranII.NativeCofinalLineOfficialInvertible
open BiranII.NativeStandardProjectivePlaneIntegral
open EPIShared.NativeOriginalSignedPlaneHigherZero
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_plane_total_transform_base
    (k : Type u) [Field k] :
    let P := originalPlane k
    let π : P ⟶ Spec (.of k) := Proj.toSpecCoeff (grade k)
    let _ : P.Over (Spec (.of k)) := ⟨π⟩
    let H := originalPlaneHyperplaneClass k
    IsIntegral P ∧ IsProper π ∧ SmoothOfRelativeDimension 2 π ∧
      P.IsProjectiveOver k ∧
      (∀ a : LineBundleClass P, ∃ d : ℤ, a = H ^ d) ∧
      classIntersectionNumber k P H H = 1 ∧
      ∀ (d : ℤ), -2 ≤ d → ∀ L : InvertibleSheaf P,
        mk L = H ^ d → Subsingleton (Cohomology L.obj 2) := by
  classical
  intro P π overP H
  let _ : P.Over (Spec (.of k)) := overP
  have hInt : IsIntegral P := actual_native_coordinate_projective_space_integral (0 : Fin 3)
  have hProper : IsProper π := original_projective_plane_to_coefficient_isProper k
  have hSmooth : SmoothOfRelativeDimension 2 π :=
    EPI.Incidence.Coble.ProperBridge.smooth_space k 2
  have hProj : P.IsProjectiveOver k := EPI.Incidence.Coble.CentreCohomology.projPlane k
  let _ : IsIntegral P := hInt
  let _ : IsProper π := hProper
  let _ : SmoothOfRelativeDimension 2 π := hSmooth
  let _ : Smooth π := SmoothOfRelativeDimension.smooth 2 π
  let _ : P.IsProjectiveOver k := hProj
  have hFact (x : P) : UniqueFactorizationMonoid (P.presheaf.stalk x) := by
    let _ := isRegularLocalRing_stalk_of_smooth π x
    infer_instance
  let _ : ∀ x : P, UniqueFactorizationMonoid (P.presheaf.stalk x) := hFact
  have hDim : topologicalKrullDim P ≤ 2 :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension π (n := 2)).le
  obtain ⟨_hCart,_hLineInt,_hLineClass,hGen⟩ := actual_original_plane_picard_generator k
  have hGen' : ∀ a : LineBundleClass P, ∃ d : ℤ, a = H ^ d := hGen
  have hχN (d : ℕ) :
      LineBundleClass.eulerCharBelow k (H ^ (d : ℤ)) 3 = ((d+2).choose 2 : ℤ) := by
    let Q : InvertibleSheaf P := ⟨Proj.twistingSheaf (grade k) (d : ℤ),
      actual_native_cofinal_line_isInvertible _ (actual_original_plane_nonnegative_cofinal k d)⟩
    have hQ : mk Q = H ^ (d : ℤ) := actual_original_plane_twist_class k d
    rw [← hQ,LineBundleClass.eulerCharBelow_mk]
    exact actual_original_plane_nonnegative_euler k d 1
  have hχ0 := hχN 0
  change LineBundleClass.eulerCharBelow k (H ^ (0 : ℤ)) 3 = 1 at hχ0
  rw [zpow_zero] at hχ0
  have hχ1 := hχN 1
  change LineBundleClass.eulerCharBelow k (H ^ (1 : ℤ)) 3 = 3 at hχ1
  rw [zpow_one] at hχ1
  have hχ2 := hχN 2
  change LineBundleClass.eulerCharBelow k (H ^ (2 : ℤ)) 3 = 6 at hχ2
  have hPow : H ^ (2 : ℤ) = H*H := by
    rw [show (2 : ℤ) = 1+1 from rfl,zpow_add,zpow_one]
  rw [hPow] at hχ2
  have hInv : classIntersectionNumber k P H⁻¹ H⁻¹ = 1 := by
    simp only [classIntersectionNumber_eq,inv_inv]
    omega
  have hSelf : classIntersectionNumber k P H H = 1 :=
    (classIntersectionNumber_inv_inv k hDim H H).symm.trans hInv
  refine ⟨hInt,hProper,hSmooth,hProj,hGen',hSelf,?_⟩
  intro d hd L hL
  let G := grade k
  let xs₀ : Fin 3 → MvPolynomial (Fin 3) k := MvPolynomial.X
  have hCov₀ : (⨆ i, Proj.basicOpen G (xs₀ i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top G xs₀ (MvPolynomial.irrelevant_eq_span_X (Fin 3) k).le
  let xs : ULift.{u} (Fin 3) → MvPolynomial (Fin 3) k := fun i => xs₀ i.down
  have hx (i : ULift.{u} (Fin 3)) : xs i ∈ G 1 :=
    MvPolynomial.X_mem_homogeneousSubmodule i.down
  have hCov : (⨆ i, Proj.basicOpen G (xs i)) = ⊤ :=
    top_unique (hCov₀.ge.trans (iSup_le (fun i => le_iSup
      (fun j : ULift.{u} (Fin 3) => Proj.basicOpen G (xs j)) (ULift.up i))))
  let M : InvertibleSheaf P :=
    ⟨Proj.twistingSheaf G d,Proj.isInvertible_twistingSheaf_of_iSup_eq_top xs hx hCov d⟩
  have hM : mk M = H ^ d := Proj.lineBundleClass_twistingSheaf_eq_zpow xs hx hCov d
  obtain ⟨e⟩ := (mk_eq_mk_iff.mp (hL.trans hM.symm))
  let _ : Subsingleton (Cohomology M.obj 2) :=
    actual_original_signed_plane_higher_zero k d hd 0
  let eH : Cohomology L.obj 2 ≃ₗ[k] Cohomology M.obj 2 :=
    cohomologyBaseLinearEquivOfIso k e 2
  exact ⟨fun x y => eH.injective (Subsingleton.elim _ _)⟩

end
end BiranII.JointOrdinary
