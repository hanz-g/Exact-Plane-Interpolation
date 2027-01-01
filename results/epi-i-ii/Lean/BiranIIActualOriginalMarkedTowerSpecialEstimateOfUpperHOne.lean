import BiranIIActualOriginalMarkedTowerHomogeneousFixedIdealHZero
import BiranIIOriginalPlaneFixedIdealAffineDegreeProfile
import BiranIIActualOriginalMarkedTotalTransformChi
import BiranIINativeMarkedGramLowerEndpoint
import EPIPaperICommonNefBetti
import EPI.CriteriaShifted
import EPIEndpointPrintedRealEstimate

/-! Paper II, Lemma 10.2 on the original arbitrary marked plane blowup tower, with only its
upper native H¹ vanishing left as an explicit assumption. The original real nef tests, all
total-transform marks, one fixed contracted ideal, and every degree refer to the same actual
tower. This is NOT an unconditional Kawamata--Viehweg proof. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open EPI.Incidence.Coble.GeometricNef
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.CriticalProjectiveX0WeightFrame
open BiranII.OriginalPlaneFixedIdealHomogeneous BiranII.OriginalPlaneLinearInfinity
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_marked_tower_special_estimate_of_upper_hOne
    {k : Type u} [Field k] [Infinite k] {X : Scheme.{u}}
    {π : X ⟶ Spec (.of k)} {n : ℕ}
    {T : OriginalMarkedPlaneTower k X π n}
    {H : LineBundleClass X} {E : Fin n → LineBundleClass X}
    (hRoster : OriginalMarkedTotalTransformRoster k T H E)
    (a : Fin n → ℕ) :
    let hBasis := (actual_original_marked_total_transform_roster_chi hRoster).1
    let _ : X.Over (Spec (.of k)) := ⟨π⟩
    let _ : IsIntegral X := hBasis.1
    let _ : IsProper π := hBasis.2.1
    let _ : SmoothOfRelativeDimension 2 π := hBasis.2.2.1
    let _ : Smooth π := SmoothOfRelativeDimension.smooth 2 π
    let _ : X.IsProjectiveOver k := hBasis.2.2.2.1
    let _ : IsNoetherian X := isNoetherian_of_finiteType π
    let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := fun x => by
      let _ := isRegularLocalRing_stalk_of_smooth π x
      infer_instance
    let hDim : topologicalKrullDim X ≤ 2 :=
      (topologicalKrullDim_eq_of_smoothOfRelativeDimension π (n := 2)).le
    let R₀ := Real.sqrt (∑ i, (a i:ℝ)^2)
    let R₁ := Real.sqrt (∑ i, ((a i:ℝ)+1)^2)
    let t : ℝ := ∑ i, (a i:ℝ)
    let N₀ : ℝ ⊗[ℤ] Additive (LineBundleClass X) :=
      R₀ ⊗ₜ[ℤ] Additive.ofMul H + ∑ i, (-(a i:ℝ)) ⊗ₜ[ℤ] Additive.ofMul (E i)
    let N₁ : ℝ ⊗[ℤ] Additive (LineBundleClass X) :=
      R₁ ⊗ₜ[ℤ] Additive.ofMul H + ∑ i, (-((a i:ℝ)+1)) ⊗ₜ[ℤ] Additive.ofMul (E i)
    let D (e : ℕ) : LineBundleClass X :=
      H^(e : ℤ) * ∏ i, E i ^ (-(a i : ℤ))
    ((∀ η : CodimensionOnePoint X, 0 ≤ (classIntersectionForm k hDim).baseChange ℝ N₁
      ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) →
      ∀ (e : ℕ), ⌊R₁⌋-2 ≤ (e:ℤ) →
        ∀ (L : InvertibleSheaf X), mk L = D e →
          Subsingleton (Cohomology L.obj 1)) →
    0 < R₀ →
    (∀ η : CodimensionOnePoint X, 0 ≤ (classIntersectionForm k hDim).baseChange ℝ N₀
      ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) →
    (∀ η : CodimensionOnePoint X, 0 ≤ (classIntersectionForm k hDim).baseChange ℝ N₁
      ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) →
    ∀ (d : ℕ), 0 < betti k (D d) 0 → 0 < betti k (D d) 1 →
    2*(betti k (D d) 0 : ℝ) - (LineBundleClass.eulerCharBelow k (D d) 3 : ℝ) ≤
      max (t-R₀) (t+(n:ℝ)-R₁)/2 ∧
    max (t-R₀) (t+(n:ℝ)-R₁)/2 ≤ (t+(n:ℝ)-R₀)/2 := by
  classical
  intro hBasis overX hInt hProper hSmooth hSm hProj hNoeth hFact hDim
    R₀ R₁ t N₀ N₁ D hKV hR₀ hN₀ hN₁
  let _ : X.Over (Spec (.of k)) := overX
  let _ : IsIntegral X := hInt
  let _ : IsProper π := hProper
  let _ : IsProper (X ↘ Spec (.of k)) := hProper
  let _ : SmoothOfRelativeDimension 2 π := hSmooth
  let _ : Smooth π := hSm
  let _ : X.IsProjectiveOver k := hProj
  let _ : IsNoetherian X := hNoeth
  let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
  let L₀ := BiranII.jetLength a
  let σ := EPI.Quartet.Criteria.normSq a
  let tN := EPI.Quartet.Criteria.total a
  have ht : (tN:ℝ) = t := by simp [tN,EPI.Quartet.Criteria.total,t]
  have hσ : (σ:ℝ) = ∑ i, (a i:ℝ)^2 := by
    simp [σ,EPI.Quartet.Criteria.normSq]
  have hShift : EPI.Quartet.Criteria.normSq (EPI.Quartet.Criteria.above a) =
      σ+2*tN+n := by
    simpa [σ,tN] using EPI.Quartet.Criteria.above_norm a
  have hτ : ((σ+2*tN+n:ℕ):ℝ) = ∑ i, ((a i:ℝ)+1)^2 := by
    rw [← hShift]
    simp [EPI.Quartet.Criteria.normSq,EPI.Quartet.Criteria.above]
  have hRad₀ : R₀ = Real.sqrt (σ:ℝ) := congrArg Real.sqrt hσ.symm
  have hRad₁ : R₁ = Real.sqrt ((σ+2*tN+n:ℕ):ℝ) := congrArg Real.sqrt hτ.symm
  have hGeom := hBasis
  unfold OriginalTotalTransformBasisInput at hGeom
  obtain ⟨_hInt,_hProper,_hSmooth,_hProj,_hGen,hSelf,hCross,hDiag,hOther,hTwo⟩ := hGeom
  obtain ⟨_hProperG,_hH,J,_hJ,_hJClass,hAll⟩ :=
    actual_original_marked_tower_fixed_weighted_ideal hRoster
  let Z : X.IdealSheafData := ∏ i, J i ^ a i
  let K : (originalPlane k).IdealSheafData := Z.map (originalMarkedTowerDown T)
  obtain ⟨hZ,hZClass,hS⟩ := hAll a
  let p : Fin n → Proj (planeGrading k) :=
    fun i => originalMarkedTowerPlaneMarks T i (⊥ : PrimeSpectrum k)
  obtain ⟨c,hc⟩ := actual_original_plane_linear_infinity_avoids_finite k p
  have hSupport : (K.support : Set (Proj (planeGrading k))) ⊆
      Proj.basicOpen (planeGrading k) (originalPlaneLinearInfinityForm k c).val := by
    intro x hx
    obtain ⟨i,hi⟩ := hS x hx
    change x = p i at hi
    rw [hi]
    exact hc i
  let P : ℕ → ℕ := fun e => match e with
    | 0 => 0
    | e+1 => Module.finrank k (originalPlaneFixedIdealForms k K e)
  have hProfile : EPI.Endpoint.Profile P :=
    actual_original_plane_fixed_ideal_homogeneous_profile k K c hSupport
  have hRead (e : ℕ) : betti k (D e) 0 = P (e+1) := by
    obtain ⟨L,hL⟩ := LineBundleClass.mk_surjective (D e)
    have hL' : mk L = H^(e:ℤ) * ∏ i,E i^(-(a i:ℤ)) := hL
    have hRead' : Module.finrank k Γ(L.obj,⊤) = P (e+1) :=
      (actual_original_marked_tower_homogeneous_fixed_ideal_hZero
        hRoster a Z hZ hZClass e L hL').2
    rw [← hL,betti_zero k L]
    exact hRead'
  have hLow : ∀ e, 0 < P (e+1) → σ ≤ e^2 := by
    intro e hPos
    by_contra hBad
    have he : e^2 < σ := lt_of_not_ge hBad
    have hLt : (e:ℝ) < R₀ := by
      rw [hRad₀]
      exact (Real.lt_sqrt (by positivity)).mpr (by exact_mod_cast he)
    have hCeilLt : (e:ℤ) < ⌈R₀⌉ :=
      Int.lt_ceil.mpr (by simpa only [Int.cast_natCast] using hLt)
    have hCeil : (e:ℤ) ≤ ⌈R₀⌉-1 := by omega
    obtain ⟨L,hL⟩ := LineBundleClass.mk_surjective (D e)
    have hL' : mk L = H^(e:ℤ) * ∏ i,E i^(-(a i:ℤ)) := hL
    have hEmpty := (BiranII.NativeMarkedGramLowerEndpoint.actual_native_primitive_roster_lower_endpoint
      k hDim H E hSelf hCross hDiag hOther a e L hL').2 hR₀ hN₀ hCeil
    have hz : betti k (D e) 0 = 0 := by
      rw [← hL,betti_zero k L,hEmpty.2]
    rw [hRead e] at hz
    omega
  let χ (e : ℕ) : ℤ := LineBundleClass.eulerCharBelow k (D e) 3
  have hRR (e : ℕ) : 2*χ e = (e:ℤ)*(e:ℤ)+3*(e:ℤ)+2 -
      ∑ i, (a i:ℤ)*((a i:ℤ)+1) :=
    actual_original_marked_total_transform_rr_explicit hRoster (e:ℤ) (fun i => (a i:ℤ))
  have hCostNat : 2*BiranII.jetLength a = ∑ i, a i*(a i+1) := by
    unfold BiranII.jetLength
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => BiranII.tri_double (a i))
  have hCost : 2*(L₀:ℤ) = ∑ i, (a i:ℤ)*((a i:ℤ)+1) := by
    exact_mod_cast hCostNat
  have hTri (e : ℕ) : 2*(BiranII.tri (e+1):ℤ) = (e:ℤ)*(e:ℤ)+3*(e:ℤ)+2 := by
    calc
      _ = ((e:ℤ)+1)*((e:ℤ)+2) := by
        have ht' : 2*BiranII.tri (e+1) = (e+1)*(e+2) := BiranII.tri_double (e+1)
        exact_mod_cast ht'
      _ = _ := by ring
  have hχ (e : ℕ) : χ e + (L₀:ℤ) = (BiranII.tri (e+1):ℤ) := by
    linarith only [hRR e,hCost,hTri e]
  have hEuler (e : ℕ) : χ e = (betti k (D e) 0:ℤ) - (betti k (D e) 1:ℤ) := by
    obtain ⟨L,hL⟩ := LineBundleClass.mk_surjective (D e)
    have hL' : mk L = H^(e:ℤ) * ∏ i,E i^(-(a i:ℤ)) := hL
    have hBtwo : betti k (D e) 2 = 0 := by
      let _ : Subsingleton (Cohomology L.obj 2) :=
        hTwo (e:ℤ) (by omega) (fun i => (a i:ℤ)) L hL'
      rw [← hL,betti_mk]
      exact Module.finrank_zero_of_subsingleton
    have hr := surface_euler k (D e)
    change χ e = (betti k (D e) 0:ℤ) - (betti k (D e) 1:ℤ) + (betti k (D e) 2:ℤ) at hr
    rw [hBtwo] at hr
    omega
  have hHigh : ∀ e, σ+2*tN+n < (e+3)^2 →
      P (e+1)+L₀ ≤ BiranII.tri (e+1) := by
    intro e he
    have hLt : R₁ < (e:ℝ)+3 := by
      rw [hRad₁]
      exact (Real.sqrt_lt (by positivity) (by positivity)).mpr (by exact_mod_cast he)
    have hFloorLt : ⌊R₁⌋ < (e:ℤ)+3 := Int.floor_lt.mpr (by exact_mod_cast hLt)
    have hFloor : ⌊R₁⌋-2 ≤ (e:ℤ) := by omega
    obtain ⟨L,hL⟩ := LineBundleClass.mk_surjective (D e)
    have hBOne : betti k (D e) 1 = 0 := by
      let _ : Subsingleton (Cohomology L.obj 1) := hKV hN₁ e hFloor L hL
      rw [← hL,betti_mk]
      exact Module.finrank_zero_of_subsingleton
    have hE := hEuler e
    rw [hBOne,hRead e] at hE
    have hχe := hχ e
    have hE0 : χ e = (P (e+1):ℤ) := hE.trans (sub_zero _)
    have hEqZ : (P (e+1):ℤ)+(L₀:ℤ) = (BiranII.tri (e+1):ℤ) :=
      (congrArg (fun z : ℤ => z + (L₀:ℤ)) hE0.symm).trans hχe
    exact_mod_cast hEqZ.le
  have hLen : 2*L₀ = σ+tN := EPI.Quartet.Criteria.length_identity a
  have hTests : EPI.Endpoint.Tests P L₀ σ tN n := ⟨hLen,hLow,hHigh⟩
  intro d hZero hOne
  have hReadD : betti k (D d) 0 = P (d+1) := hRead d
  have hE := hEuler d
  have hχd := hχ d
  have hSpecial : EPI.Endpoint.Special P L₀ d := by
    refine ⟨by rw [← hReadD]; exact hZero,?_⟩
    rw [hReadD] at hE
    have hOneZ : 0 < (betti k (D d) 1:ℤ) := by exact_mod_cast hOne
    have hSZ : (BiranII.tri (d+1):ℤ) < (P (d+1):ℤ)+(L₀:ℤ) := by
      linarith only [hχd,hE,hOneZ]
    exact_mod_cast hSZ
  have hBnd := EPI.Endpoint.printed_estimate_from_tests hTests hProfile hSpecial (χ d) hχd
  rw [ht,← hRad₀,← hRad₁] at hBnd
  rw [hReadD]
  exact hBnd

end
end BiranII.JointOrdinary
