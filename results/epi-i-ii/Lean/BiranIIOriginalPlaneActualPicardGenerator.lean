import EPIPaperIPlaneLineIso
import EPIPaperIActualOriginalFirstStrictSexticWeightedTensorInverse
import BiranIINativeStandardProjectivePlaneIntegral
import BiranIIOriginalPlaneNonnegativeEulerInputs
import BiranIINativeCofinalLineOfficialInvertible
import BiranIIJointOrdinarySmoothMarks
import TauCeti.AlgebraicGeometry.CartierDivisor.Excision
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Picard
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-! The actual original Fin3 projective plane has Picard group generated
by the native O(1) class. Use the previously constructed coordinate line
X_1 = 0, its actual integral projective-line model and the native
homogeneous ideal equation O(-1). Its complement is the actual polynomial
UFD affine chart, so actual Picard excision applies. -/
namespace BiranII.OriginalPlaneActualPicardGenerator
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.Modules Scheme.IdealSheafData
open EPI.Incidence.Coble.ProjCoordinates
open EPI.Incidence.Coble.FirstNormalNativeLine
open EPI.Incidence.Coble.Copies
open BiranII.NativeStandardProjectivePlaneIntegral
open BiranII.OriginalPlaneNonnegativeEulerInputs BiranII.NativeCofinalLineOfficialInvertible
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.CriticalOriginalProjectivePlaneProper
open EPI.ActualOpenDualFrame
open BiranII.JointOrdinary
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_plane_picard_generator (k : Type u) [Field k] :
    let P := originalPlane k
    let E : P.IdealSheafData := EPI.Incidence.Coble.FiberEquation.line k
    let Q := Proj.twistingSheaf (grade k) 1
    let H := mk (⟨Q,actual_native_cofinal_line_isInvertible Q
      (actual_original_plane_nonnegative_cofinal k 1)⟩ : InvertibleSheaf P)
    ∃ hCart : E.IsEffectiveCartier,
      IsIntegral E.subscheme ∧ (mk hCart.toInvertibleSheaf)⁻¹ = H ∧
      (∀ a : LineBundleClass P, ∃ d : ℤ, a = H ^ d) := by
  classical
  intro P E Q H
  let G := grade k
  let π := Proj.toSpecCoeff G
  let _ : SmoothOfRelativeDimension 2 π := EPI.Incidence.Coble.ProperBridge.smooth_space k 2
  let _ : Smooth π := SmoothOfRelativeDimension.smooth 2 π
  let _ : IsProper π := original_projective_plane_to_coefficient_isProper k
  let _ : IsIntegral P := actual_native_coordinate_projective_space_integral (0 : Fin 3)
  let _ : IsNoetherian P := isNoetherian_of_finiteType π
  have hFact (x : P) : UniqueFactorizationMonoid (P.presheaf.stalk x) := by
    let _ := isRegularLocalRing_stalk_of_smooth π x
    infer_instance
  let _ : ∀ x : P, UniqueFactorizationMonoid (P.presheaf.stalk x) := hFact
  let _ : IsIntegral (space k 1) := actual_native_coordinate_projective_space_integral (0 : Fin 2)
  have hInt : IsIntegral E.subscheme :=
    IsIntegral.of_isIso (EPI.Incidence.Coble.StrictLine.model k).hom
  let _ : IsIntegral E.subscheme := hInt
  have hF : (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) k).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X k 1
  have hNZ : (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) k) ≠ 0 :=
    MvPolynomial.X_ne_zero _
  have hCart : E.IsEffectiveCartier := actual_original_first_homogeneous_plane_ideal_cartier k hF hNZ
  obtain ⟨e,_⟩ := actual_original_first_homogeneous_ideal_is_negative_twist k hF hNZ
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
    ⟨Proj.twistingSheaf G (-1),Proj.isInvertible_twistingSheaf_of_iSup_eq_top xs hx hCov (-1)⟩
  have hM : mk M = mk hCart.toInvertibleSheaf :=
    mk_eq_mk_iff.mpr ⟨e ≪≫ eqToIso hCart.toInvertibleSheaf_obj.symm⟩
  have hTwist : mk M = H ^ (-1 : ℤ) :=
    Proj.lineBundleClass_twistingSheaf_eq_zpow xs hx hCov (-1 : ℤ)
  have hClass : (mk hCart.toInvertibleSheaf)⁻¹ = H := by
    rw [← hM,hTwist,zpow_neg_one,inv_inv]
  refine ⟨hCart,hInt,hClass,?_⟩
  let S := MvPolynomial (Fin 2) k
  let j : Spec (CommRingCat.of S) ⟶ P := inclusion k (1 : Fin 3)
  let U : P.Opens := E.support.compl
  have hRange : Set.range j = (U : Set P) := by
    ext x
    obtain ⟨i,y,rfl⟩ := EPI.Incidence.Coble.ProjCoordinates.covered x
    have hLocal : E.comap (inclusion k i) =
        EPI.Incidence.Coble.Hypersurface.principal (coords k i (1 : Fin 3)) := by
      change (EPI.Incidence.Coble.FiberEquation.line k).comap (inclusion k i) = _
      rw [EPI.Incidence.Coble.FiberEquation.line,EPI.Incidence.Coble.Hypersurface.restrict,
        EPI.Incidence.Coble.Hypersurface.localIdeal,EPI.Incidence.Coble.Hypersurface.equation,
        EPI.Incidence.Coble.ProjCoordinates.dehom_X]
    have hLeft : inclusion k i y ∈ Set.range j ↔
        y ∈ PrimeSpectrum.basicOpen (coords k i (1 : Fin 3)) := by
      change y ∈ inclusion k i ⁻¹ᵁ (inclusion k (1 : Fin 3)).opensRange ↔ _
      rw [EPI.Incidence.Coble.ProjCoordinates.preimage]
      rfl
    have hRight : y ∈ PrimeSpectrum.basicOpen (coords k i (1 : Fin 3)) ↔
        inclusion k i y ∉ E.support := by
      rw [← EPI.Incidence.Coble.Saturation.open_spec,← hLocal]
      change y ∉ (E.comap (inclusion k i)).support ↔ _
      rw [support_comap]
      rfl
    exact hLeft.trans hRight
  let eU : Spec (CommRingCat.of S) ≅ U.toScheme :=
    IsOpenImmersion.isoOfRangeEq j U.ι (hRange.trans U.range_ι.symm)
  have hFac : eU.hom ≫ U.ι = j :=
    IsOpenImmersion.isoOfRangeEq_hom_fac j U.ι (hRange.trans U.range_ι.symm)
  let _ : Subsingleton (LineBundleClass (Spec (CommRingCat.of S))) :=
    LineBundleClass.subsingleton_spec (R := CommRingCat.of S)
  intro a
  have ha : LineBundleClass.pullback j a = 1 := Subsingleton.elim _ _
  have hPull : LineBundleClass.pullback eU.hom (LineBundleClass.pullback U.ι a) = 1 := by
    rw [LineBundleClass.pullback_comp,hFac,ha]
  have hU : LineBundleClass.pullback U.ι a = 1 := by
    have hInv := congrArg (LineBundleClass.pullback eU.inv) hPull
    rw [LineBundleClass.pullback_comp,eU.inv_hom_id,LineBundleClass.pullback_id,
      LineBundleClass.pullback_one] at hInv
    exact hInv
  obtain ⟨d,hd⟩ := (hCart.pullback_compl_eq_one_iff a).mp hU
  exact ⟨d,hd.symm.trans (congrArg (fun x : LineBundleClass P => x ^ d) hClass)⟩

end
end BiranII.OriginalPlaneActualPicardGenerator
