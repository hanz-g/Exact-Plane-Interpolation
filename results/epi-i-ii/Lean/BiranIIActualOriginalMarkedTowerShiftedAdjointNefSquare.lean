import BiranIIActualOriginalMarkedTowerHyperplanePrimeNonnegative
import BiranIIActualOriginalTotalTransformPairingRR
import BiranIIActualOriginalMarkedTowerShiftedAdjointPositiveSquare
import BiranIINativeMarkedGramLowerEndpoint
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-! II Lemma 10.2: the genuine original total-transform coordinate
class with orders a+1 and degree d+3 is prime-nonnegative and
has positive self-intersection whenever the actual real square-zero
class N(a+1) is nef and d is at least floor(||a+1||)-2.
This proves the actual geometric/numerical input to adjoint
vanishing on the same tower. No canonical line identification or
Kawamata--Viehweg cohomology theorem is asserted here. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open BiranII.NativeMarkedGramLowerEndpoint
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_original_marked_tower_shifted_adjoint_nef_square
    {k : Type u} [Field k] {X : Scheme.{u}} {π : X ⟶ Spec (.of k)}
    {n : ℕ}
    {T : OriginalMarkedPlaneTower k X π n}
    {H : LineBundleClass X} {E : Fin n → LineBundleClass X}
    (hRoster : OriginalMarkedTotalTransformRoster k T H E)
    (hBasis : OriginalTotalTransformBasisInput k π n H E)
    (a : Fin n → ℕ) (d : ℕ) :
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
    let hdim : topologicalKrullDim X ≤ 2 :=
      (topologicalKrullDim_eq_of_smoothOfRelativeDimension π (n := 2)).le
    let b : Fin n → ℤ := fun i => (a i : ℤ)+1
    let R₁ := Real.sqrt (∑ i, (b i : ℝ)^2)
    let N₁ : ℝ ⊗[ℤ] Additive (LineBundleClass X) :=
      R₁ ⊗ₜ[ℤ] Additive.ofMul H + ∑ i, (-(b i : ℝ)) ⊗ₜ[ℤ] Additive.ofMul (E i)
    let C : LineBundleClass X := H^((d : ℤ)+3) * ∏ i, E i ^ (-b i)
    (∀ η : CodimensionOnePoint X, 0 ≤ ((classIntersectionForm k hdim).baseChange ℝ) N₁
      ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) →
      ⌊R₁⌋-2 ≤ (d : ℤ) →
      (∀ η : CodimensionOnePoint X, 0 ≤ classIntersectionNumber k X C (primeDivisorClass η)) ∧
      0 < classIntersectionNumber k X C C := by
  classical
  intro overX hInt hProper hSmooth hSm hProj hNoeth hFact hdim b R₁ N₁ C hNef hFloor
  let _ : X.Over (Spec (.of k)) := overX
  let _ : IsIntegral X := hInt
  let _ : IsProper π := hProper
  let _ : SmoothOfRelativeDimension 2 π := hSmooth
  let _ : Smooth π := hSm
  let _ : X.IsProjectiveOver k := hProj
  let _ : IsNoetherian X := hNoeth
  let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
  have hPair := (actual_original_total_transform_pairing_rr π H E hBasis).2.1
  have hHnef := actual_original_marked_tower_total_hyperplane_prime_nonnegative hdim hRoster
  have hSquare := (actual_original_marked_tower_shifted_adjoint_positive_square
    hRoster hBasis a d hFloor).2
  unfold OriginalTotalTransformBasisInput at hBasis
  obtain ⟨_hInt,_hProper,_hSmooth,_hProj,hGen,hSelf,hCross,hDiag,hOther,_hTwo⟩ := hBasis
  have hRlt : R₁ < (d : ℝ)+3 := by
    have h₀ := Int.lt_floor_add_one R₁
    have h₁ : ⌊R₁⌋+1 ≤ (d : ℤ)+3 := by omega
    have h₂ : (⌊R₁⌋ : ℝ)+1 ≤ (d : ℝ)+3 := by exact_mod_cast h₁
    linarith only [h₀,h₂]
  refine ⟨?_,hSquare⟩
  intro η
  obtain ⟨e,w,hClass⟩ := hGen (primeDivisorClass η)
  have hE : classIntersectionNumber k X H (primeDivisorClass η) = e := by
    rw [hClass]
    have h := hPair 1 e (fun _ => 0) w
    simpa only [zpow_one,neg_zero,zpow_zero,Finset.prod_const_one,mul_one,one_mul,
      zero_mul,Finset.sum_const_zero,sub_zero] using h
  have he : (0 : ℝ) ≤ (e : ℝ) := by
    have h := hHnef η
    rw [hE] at h
    exact_mod_cast h
  have hNPair : ((classIntersectionForm k hdim).baseChange ℝ) N₁
      ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η)) =
      R₁*(e : ℝ) - ∑ i, (b i : ℝ)*(w i : ℝ) := by
    rw [hClass]
    exact actual_native_primitive_roster_real_integer_pairing k hdim H E hSelf
      hCross hDiag hOther R₁ (fun i => (b i : ℝ)) e w
  have hR : 0 ≤ R₁*(e : ℝ) - ∑ i, (b i : ℝ)*(w i : ℝ) := hNPair ▸ hNef η
  have hA : classIntersectionNumber k X C (primeDivisorClass η) =
      ((d : ℤ)+3)*e - ∑ i, b i*w i := by
    rw [hClass]
    exact hPair ((d : ℤ)+3) e b w
  have hAReal := congrArg (fun z : ℤ => (z : ℝ)) hA
  push_cast at hAReal
  have hp : 0 ≤ ((d : ℝ)+3-R₁)*(e : ℝ) :=
    mul_nonneg (sub_nonneg.mpr hRlt.le) he
  have hP : 0 ≤ (classIntersectionNumber k X C (primeDivisorClass η) : ℝ) := by
    rw [hAReal]
    calc
      0 ≤ R₁*(e : ℝ) - (∑ i, (b i : ℝ)*(w i : ℝ)) +
          ((d : ℝ)+3-R₁)*(e : ℝ) := add_nonneg hR hp
      _ = _ := by ring
  exact_mod_cast hP

end
end BiranII.JointOrdinary
