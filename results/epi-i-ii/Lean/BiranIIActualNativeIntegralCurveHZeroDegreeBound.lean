import EPIPaperICommonNefEnds
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.Cohomology.Affine
import TauCeti.AlgebraicGeometry.Cohomology.Trivial

/-! Paper II, Proposition 4.5. On an actual proper integral curve (possibly singular), a genuine
line class of degree one forces constant functions to have rank one. Every other invertible
sheaf of nonnegative degree has h⁰ at most degree+1. A nonzero section gives an actual effective
Cartier zero divisor, and H¹ of its finite support vanishes by native affine cohomology. No
assumed curve Riemann--Roch or smoothness. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_integral_curve_hZero_degree_bound
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    (hdim : topologicalKrullDim X ≤ 1)
    (A : LineBundleClass X) (hA : A.eulerDegree k = 1)
    (L : InvertibleSheaf X) (hL : 0 ≤ L.eulerDegree k) :
    (Module.finrank k (Cohomology L.obj 0) : ℤ) ≤ L.eulerDegree k + 1 := by
  classical
  have hConst : Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 0) = 1 :=
    (finrank_cohomology_zero_trivial_eq_one_iff_bijective k).mpr
      (LineBundleClass.bijective_baseRingToGlobalSections_of_eulerDegree_eq_one (k := k) A hA)
  let _ : RelativeDimensionLE 1 (X ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hdim
  by_cases hZero : Module.finrank k (Cohomology L.obj 0) = 0
  · rw [hZero]
    simpa using (show (0 : ℤ) ≤ L.eulerDegree k + 1 by omega)
  · have hPos : 0 < Module.finrank k (Cohomology L.obj 0) := Nat.pos_of_ne_zero hZero
    rw [finrank_cohomology_zero_eq_finrank_globalSections] at hPos
    let _ : Nontrivial Γ(L.obj,⊤) := Module.nontrivial_of_finrank_pos hPos
    obtain ⟨s,hs⟩ := exists_ne (0 : Γ(L.obj,⊤))
    obtain ⟨I,hI,hClass⟩ := L.exists_isEffectiveCartier_of_ne_zero s hs
    let Q := L.tensorProduct hI.toInvertibleSheaf
    have hQ : mk Q = mk (InvertibleSheaf.trivial X) := by
      change mk (L.tensorProduct hI.toInvertibleSheaf) = _
      rw [mk_tensorProduct,hClass,mul_inv_cancel,mk_trivial]
    obtain ⟨eQ⟩ := mk_eq_mk_iff.mp hQ
    let _ := overClosed k I
    let _ : I.subschemeι.IsOver (Spec (.of k)) := ⟨rfl⟩
    have := hI.isFinite_subschemeι_comp (f := X ↘ Spec (.of k))
    let _ : IsAffine I.subscheme := isAffine_of_isAffineHom
      (I.subschemeι ≫ X ↘ Spec (.of k))
    let J := EPI.ActualNormalConnecting.restricted I L.obj
    let _ : J.IsQuasicoherent := by
      dsimp [J,EPI.ActualNormalConnecting.restricted]
      infer_instance
    let _ : Subsingleton (Cohomology J 1) :=
      subsingleton_cohomology_succ_of_isAffine J 0
    have hPush : Subsingleton (Cohomology (nativePushPullLine I.subschemeι L.obj) 1) :=
      (I.subschemeι.cohomologyPushforwardBaseLinearEquiv k J 1).injective.subsingleton
    obtain ⟨hz,hS⟩ := actual_native_closed_ideal_line_shortExact I L.obj
      (EPI.ExtRow.Thickening.frames_line L)
    let S := ShortComplex.mk (nativeIdealLineMultiplication I L.obj)
      (nativePushPullLineUnit I.subschemeι L.obj) hz
    have hExact : S.ShortExact := hS
    have hFiniteQ := finite_cohomology_of_isProper k Q.obj 1
    let _ : Module.Finite k (Cohomology S.X₁ 1) := hFiniteQ
    have hRank : Module.finrank k (Cohomology L.obj 1) ≤
        Module.finrank k (Cohomology Q.obj 1) := by
      change Module.finrank k (Cohomology S.X₂ 1) ≤ Module.finrank k (Cohomology S.X₁ 1)
      apply LinearMap.finrank_le_finrank_of_surjective
        (f := cohomologyMapBaseLinear k X S.f 1)
      rw [coe_cohomologyMapBaseLinear]
      exact fun y => (exact_cohomologyMap_cohomologyMap hExact 1 y).mp (hPush.elim _ _)
    have hIso := finrank_cohomology_congr k eQ 1
    have hTop := L.eulerDegree_eq_finrank_sub k
    rw [hConst] at hTop
    omega

end
end BiranII.JointOrdinary
