import BiranIIActualOriginalTotalTransformPairingRR
import BiranIIActualOriginalTotalTransformPrimeSubtraction
import BiranIIOriginalQuadraticObstructionRRLimits
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-! Paper II, Proposition 4.3 (Quadratic obstruction) on the actual arbitrary finite marked
point-blowup tower, including infinitely near points. The same original total-transform H,E give
integral coordinates and the real class P=D(1;w). Nefness is tested on the actual native prime
divisor classes on this same scheme. The exact quadratic RR limit, actual effective prime
subtraction and native top cohomology yield the printed asymptotic inequality. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open EPI.Incidence.Coble.GeometricNef
open Filter Topology
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u

/-- Literal normalized directional obstruction using the actual
real Chow pairing, not a numerical substitute for nonnefness. -/
def OriginalMarkedQuadraticObstructionCondition
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsIntegral X] [IsLocallyNoetherian X] [X.IsProjectiveOver k]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (hDim : topologicalKrullDim X ≤ 2) {n : ℕ}
    (H : LineBundleClass X) (E : Fin n → LineBundleClass X) : Prop :=
  let D (d : ℤ) (m : Fin n → ℤ) := H^d * ∏ i, E i ^ (-m i)
  let N (w : Fin n → ℝ) : ℝ ⊗[ℤ] Additive (LineBundleClass X) :=
    (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul H + ∑ i, (-w i) ⊗ₜ[ℤ] Additive.ofMul (E i)
  ∀ (R : ℕ → ℝ) (d : ℕ → ℤ) (m : ℕ → Fin n → ℤ) (w : Fin n → ℝ),
    Tendsto R atTop atTop →
    Tendsto (fun j => (d j : ℝ)/R j) atTop (𝓝 1) →
    (∀ i, Tendsto (fun j => (m j i : ℝ)/R j) atTop (𝓝 (w i))) →
    (∑ i, w i^2) = 1 →
    (¬ ∀ η : CodimensionOnePoint X, 0 ≤
      (classIntersectionForm k hDim).baseChange ℝ (N w)
        ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) →
    ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ j in atTop, ε*(R j)^2 ≤ (betti k (D (d j) (m j)) 0 : ℝ) -
        max (LineBundleClass.eulerCharBelow k (D (d j) (m j)) 3 : ℝ) 0

/-- Actual native consumer on the same total-transform classes. The
geometric hypotheses are all the actual tower's already proved facts. -/
theorem actual_original_quadratic_obstruction_on_total_transform_basis
    {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (π : X ⟶ Spec (.of k)) {n : ℕ}
    (H : LineBundleClass X) (E : Fin n → LineBundleClass X)
    (hBasis : OriginalTotalTransformBasisInput k π n H E)
    (hProj : let _ : X.Over (Spec (.of k)) := ⟨π⟩; X.IsProjectiveOver k)
    (hDim : topologicalKrullDim X ≤ 2) :
    let _ : X.Over (Spec (.of k)) := ⟨π⟩
    let _ : X.IsProjectiveOver k := hProj
    OriginalMarkedQuadraticObstructionCondition k hDim H E := by
  classical
  intro overX projX
  let _ : X.Over (Spec (.of k)) := overX
  let _ : X.IsProjectiveOver k := projX
  let D (d : ℤ) (m : Fin n → ℤ) : LineBundleClass X := H^d * ∏ i, E i ^ (-m i)
  let N (w : Fin n → ℝ) : ℝ ⊗[ℤ] Additive (LineBundleClass X) :=
    (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul H + ∑ i, (-w i) ⊗ₜ[ℤ] Additive.ofMul (E i)
  change ∀ (R : ℕ → ℝ) (d : ℕ → ℤ) (m : ℕ → Fin n → ℤ) (w : Fin n → ℝ),
    Tendsto R atTop atTop →
    Tendsto (fun j => (d j : ℝ)/R j) atTop (𝓝 1) →
    (∀ i, Tendsto (fun j => (m j i : ℝ)/R j) atTop (𝓝 (w i))) →
    (∑ i, w i^2) = 1 →
    (¬ ∀ η : CodimensionOnePoint X, 0 ≤
      (classIntersectionForm k hDim).baseChange ℝ (N w)
        ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) →
    ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ j in atTop, ε*(R j)^2 ≤ (betti k (D (d j) (m j)) 0 : ℝ) -
        max (LineBundleClass.eulerCharBelow k (D (d j) (m j)) 3 : ℝ) 0
  intro R d m w hR hd hm hIso hN
  push Not at hN
  obtain ⟨η,hη⟩ := hN
  obtain ⟨_hBij,hPair,hRR⟩ := actual_original_total_transform_pairing_rr π H E hBasis
  obtain ⟨a,b,hC,hSub⟩ := actual_original_total_transform_prime_subtraction π H E hBasis η
  let C : LineBundleClass X := primeDivisorClass η
  have hC' : C = D a b := hC
  have hPair' (d d' : ℤ) (v v' : Fin n → ℤ) :
      classIntersectionNumber k X (D d v) (D d' v') = d*d' - ∑ i, v i*v' i :=
    hPair d d' v v'
  have hOne : D 1 (fun _ => 0) = H := by simp [D]
  have hH : classIntersectionNumber k X H C = a := by
    have h := hPair' 1 a (fun _ => 0) b
    rw [hOne,← hC'] at h
    simpa using h
  have hE (i : Fin n) : classIntersectionNumber k X (E i) C = b i := by
    let v (j : Fin n) : ℤ := if j=i then -1 else 0
    have hProd : (∏ j, E j ^ (-v j)) = E i := by
      rw [Finset.prod_eq_single i]
      · simp [v]
      · intro j _ hne
        simp [v,hne]
      · intro h
        exact (h (Finset.mem_univ i)).elim
    have hUnit : D 0 v = E i := by
      change H ^ (0 : ℤ) * (∏ j, E j ^ (-v j)) = E i
      rw [zpow_zero,one_mul,hProd]
    have hSum : (∑ j, v j*b j) = -(b i) := by
      rw [Finset.sum_eq_single i]
      · simp [v]
      · intro j _ hne
        simp [v,hne]
      · intro h
        exact (h (Finset.mem_univ i)).elim
    have h := hPair' 0 a v b
    rw [hUnit,← hC',hSum] at h
    simpa using h
  let B := (classIntersectionForm k hDim).baseChange ℝ
  let W : ℝ ⊗[ℤ] Additive (LineBundleClass X) := (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul C
  let f := B.flip W
  have hEval (r : ℝ) (M : LineBundleClass X) :
      f (r ⊗ₜ[ℤ] Additive.ofMul M) = r*(classIntersectionNumber k X M C : ℝ) := by
    change ((classIntersectionForm k hDim).baseChange ℝ)
      (r ⊗ₜ[ℤ] Additive.ofMul M)
        ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul C) = _
    rw [LinearMap.BilinForm.baseChange_tmul,classIntersectionForm_apply]
    simp only [mul_one,zsmul_eq_mul]
    exact mul_comm _ _
  change f ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul H +
    ∑ i, (-w i) ⊗ₜ[ℤ] Additive.ofMul (E i)) < 0 at hη
  have hFSum : (∑ i, f ((-w i) ⊗ₜ[ℤ] Additive.ofMul (E i))) =
      ∑ i, (-w i)*(b i : ℝ) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hEval,hE]
  rw [map_add,map_sum,hFSum,hEval,hH] at hη
  have hNeg : (a : ℝ) - ∑ i, w i*(b i : ℝ) < 0 := by
    simpa only [one_mul,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg] using hη
  let χ (M : LineBundleClass X) := LineBundleClass.eulerCharBelow k M 3
  let linear (M : LineBundleClass X) := χ M - χ M⁻¹
  have hRR' (d : ℤ) (v : Fin n → ℤ) :
      2*χ (D d v) = 2*χ 1 + (d*d - ∑ i, v i*v i) +
        (d*linear H - ∑ i, v i*linear (E i)) := hRR d v
  have hRealRR (d : ℤ) (v : Fin n → ℤ) :
      (χ (D d v) : ℝ) =
        originalRRPolynomial (χ 1 : ℝ) (linear H : ℝ) (fun i => (linear (E i) : ℝ)) d v := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (hRR' d v)
    push_cast at h
    have hSq : (∑ i, (v i : ℝ)*(v i : ℝ)) = ∑ i, (v i : ℝ)^2 := by
      simp only [pow_two]
    rw [hSq] at h
    unfold originalRRPolynomial
    nlinarith only [h]
  obtain ⟨θ,ε,_hθ,hε,hEventually⟩ :=
    original_quadratic_rr_obstruction_limits (χ 1 : ℝ) (linear H : ℝ)
      (fun i => (linear (E i) : ℝ)) R d m w a b hR hd hm hIso hNeg
  refine ⟨ε,hε,?_⟩
  filter_upwards [hEventually] with j hj
  let l : ℕ := ⌊θ*R j⌋₊
  let d' : ℤ := d j-(l : ℤ)*a
  let v' (i : Fin n) : ℤ := m j i-(l : ℤ)*b i
  have hDegree : -2 ≤ d' := hj.1
  have hGap : ε*(R j)^2 ≤
      originalRRPolynomial (χ 1 : ℝ) (linear H : ℝ)
        (fun i => (linear (E i) : ℝ)) d' v' -
      max (originalRRPolynomial (χ 1 : ℝ) (linear H : ℝ)
        (fun i => (linear (E i) : ℝ)) (d j) (m j)) 0 := hj.2
  have hNative : χ (D d' v') ≤ (betti k (D (d j) (m j)) 0 : ℤ) :=
    hSub (d j) (m j) l hDegree
  have hNativeReal : (χ (D d' v') : ℝ) ≤ (betti k (D (d j) (m j)) 0 : ℝ) := by
    exact_mod_cast hNative
  rw [← hRealRR d' v',← hRealRR (d j) (m j)] at hGap
  change ε*(R j)^2 ≤ (betti k (D (d j) (m j)) 0 : ℝ) -
    max (χ (D (d j) (m j)) : ℝ) 0
  linarith only [hNativeReal,hGap]

/-- Original Proposition 4.3 without any assumed pairing, cohomology
vanishing, projectivity or alternative geometric model. The precise
total-transform roster of the actual fixed marked tower and its
coordinate bijection are produced from the actual tower itself. -/
theorem actual_original_proposition_four_three
    {k : Type u} [Field k] {X : Scheme.{u}} {π : X ⟶ Spec (.of k)} {n : ℕ}
    (T : OriginalMarkedPlaneTower k X π n) :
    let _ : X.Over (Spec (.of k)) := ⟨π⟩
    ∃ (H : LineBundleClass X) (E : Fin n → LineBundleClass X),
      OriginalMarkedTotalTransformRoster k T H E ∧
      ∃ (hInt : IsIntegral X) (hNoeth : IsLocallyNoetherian X)
        (hProj : X.IsProjectiveOver k)
        (hFact : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
        (hDim : topologicalKrullDim X ≤ 2),
        let _ : IsIntegral X := hInt
        let _ : IsLocallyNoetherian X := hNoeth
        let _ : X.IsProjectiveOver k := hProj
        let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
        Function.Bijective (fun z : ℤ × (Fin n → ℤ) =>
          H^z.1 * ∏ i, E i ^ (-z.2 i)) ∧
        OriginalMarkedQuadraticObstructionCondition k hDim H E := by
  classical
  intro overX
  let _ : X.Over (Spec (.of k)) := overX
  obtain ⟨H,E,hRoster,hBasis⟩ := actual_original_finite_marked_tower_total_transforms T
  have hGeom := hBasis
  unfold OriginalTotalTransformBasisInput at hGeom
  obtain ⟨hInt,hProper,hSmooth,hProj,_hRemaining⟩ := hGeom
  let _ : IsIntegral X := hInt
  let _ : IsProper π := hProper
  let _ : SmoothOfRelativeDimension 2 π := hSmooth
  let _ : Smooth π := SmoothOfRelativeDimension.smooth 2 π
  let _ : X.IsProjectiveOver k := hProj
  have hNoeth : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  let _ : IsLocallyNoetherian X := hNoeth
  have hFact (x : X) : UniqueFactorizationMonoid (X.presheaf.stalk x) := by
    let _ := isRegularLocalRing_stalk_of_smooth π x
    infer_instance
  let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
  have hDim : topologicalKrullDim X ≤ 2 :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension π (n := 2)).le
  obtain ⟨hBij,_hPair,_hRR⟩ := actual_original_total_transform_pairing_rr π H E hBasis
  refine ⟨H,E,hRoster,hInt,hNoeth,hProj,hFact,hDim,hBij,?_⟩
  exact actual_original_quadratic_obstruction_on_total_transform_basis π H E hBasis hProj hDim

end
end BiranII.JointOrdinary
