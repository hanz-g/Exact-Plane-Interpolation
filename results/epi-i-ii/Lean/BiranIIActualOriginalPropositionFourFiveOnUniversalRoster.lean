import BiranIIActualOriginalPrimitiveNefIsotropicSections
import BiranIIActualNativeRationalTotalTransformIntegralNef
import BiranIIOriginalCriticalCutoffNormalization
import BiranIIActualOriginalOrdinaryTotalTransformHZero
import BiranIIOriginalRationalUnitPrimitiveOrders
import BiranIIActualOriginalLemmaFourFour
import BiranIIActualOriginalPropositionFourThree
import BiranIIOriginalFiniteCanonicalFirstSignedClass
import EPIPaperIOriginalLabelledPointDisjointness
import BiranIICompactSphere
import EPI.CubicFamily
import EPI.GenericOrder
import EPI.CriticalTests

/-! Paper II, Proposition 4.5 (small inner planes), on one literal original ordinary marked Fin3
plane blowup. The very-general condition is the universal minimal-rank condition already
realized by the exact countable exceptional family, not a premise of expected interpolation. All
directions, sequences, integral orders and degrees use the same marked surface. The negative-K
rational case is the actual native primitive degree-one-prime argument; the nine-equal case
reuses the existing exact nine-point polynomial proof. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Topology
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open EPI.Incidence.Coble.GeometricNef
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIPaperI.OriginalLabelledPointDisjointness
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
open BiranII.OriginalFiniteCanonicalFirstSignedClass
open EPIShared.ActualAtSitesMatrix
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Literal positive unit directions Ω_s. -/
def OriginalSmallPlaneUnit {s : ℕ} (w : Fin s → ℝ) : Prop :=
  (∀ i, 0 < w i) ∧ (∑ i,w i^2) = 1

/-- The two critical tests of the original ordinary plane system, the
upper test being redundant when the critical length is exactly triangular. -/
def OriginalSmallPlaneExactSequence {k : Type u} [Field k] {s : ℕ}
    (p : Fin s → k × k) (w : Fin s → ℝ) : Prop :=
  ∃ (a : ℕ → Fin s → ℕ) (c : ℕ → ℕ),
    let R (j : ℕ) := Real.sqrt (∑ i,(a j i : ℝ)^2)
    Tendsto R atTop atTop ∧
      (∀ i, Tendsto (fun j => (a j i : ℝ)/R j) atTop (𝓝 (w i))) ∧
      ∀ j, BiranII.critical (BiranII.jetLength (a j)) (c j) ∧
        planeExact (a j) p (c j) ∧
        planeExact (a j) p (c j+1)

/-- Every integral order list on the positive real ray, in every cutoff. -/
def OriginalSmallPlaneEveryIntegralScale {k : Type u} [Field k] {s : ℕ}
    (p : Fin s → k × k) (w : Fin s → ℝ) : Prop :=
  ∀ (m : Fin s → ℕ) (r : ℝ), 0 ≤ r →
    (∀ i, (m i : ℝ) = r*w i) → ∀ d : ℕ, planeExact m p d

private theorem small_unit_sum {s : ℕ} (hs : s ≤ 9) (w : Fin s → ℝ)
    (hIso : (∑ i,w i^2) = 1) :
    (∑ i,w i) ≤ 3 ∧ ((∑ i,w i) = 3 → s=9 ∧ ∀ i,w i=1/3) := by
  have hSum : (∑ i,(3*w i-1)^2) = 9*(∑ i,w i^2)-6*(∑ i,w i)+(s : ℝ) := by
    calc
      _ = ∑ i,(9*w i^2-6*w i+1) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
          Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rw [hIso,mul_one] at hSum
  have hn : 0 ≤ ∑ i,(3*w i-1)^2 := Finset.sum_nonneg fun i _ => sq_nonneg (3*w i-1)
  have hs' : (s : ℝ) ≤ 9 := by exact_mod_cast hs
  constructor
  · linarith only [hSum,hn,hs']
  · intro h
    rw [h] at hSum
    have hs9 : (s : ℝ) = 9 := by linarith only [hSum,hn,hs']
    have hzero : (∑ i,(3*w i-1)^2) = 0 := by linarith only [hSum,hs9]
    refine ⟨by exact_mod_cast hs9,?_⟩
    intro i
    have hle := Finset.single_le_sum (fun j _ => sq_nonneg (3*w j-1)) (Finset.mem_univ i)
    rw [hzero] at hle
    have heq := sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg (3*w i-1)))
    linarith only [heq]

private theorem cutoff_zero {k : Type u} [Field k] {s : ℕ}
    (p : Fin s → k × k) (m : Fin s → ℕ) : planeExact m p 0 := by
  refine planeExact_of_injective ?_ (Nat.zero_le _)
  intro x y _
  funext i
  exact Fin.elim0 i

private theorem same_general_nine {k : Type u} [Field k] {s : ℕ}
    (h9 : s = 9) (p : Fin s → k × k)
    (hVG : ∀ (m : Fin s → ℕ) (d : ℕ), planeDim m p d = genericDim m d)
    (m d : ℕ) : planeExact (fun _ => m) p d := by
  subst s
  cases d with
  | zero => exact cutoff_zero p _
  | succ d =>
    have h := EPI.Cubic.nine_all ℚ m d
    have ht := (genericDim_eq_iff (d+1) (fun _ : Fin 9 => m)).mpr (primeTest_of_planeExact h)
    exact (hVG _ _).trans ht

private theorem roster_reindex
    {k : Type u} [Field k] {X : Scheme.{u}} {π : X ⟶ Spec (.of k)} {s r : ℕ}
    (e : s = r) {T : OriginalMarkedPlaneTower k X π s}
    {H : LineBundleClass X} {E : Fin s → LineBundleClass X}
    (h : OriginalMarkedTotalTransformRoster k T H E) :
    ∃ T' : OriginalMarkedPlaneTower k X π r,
      OriginalMarkedTotalTransformRoster k T' H (fun i => E (Fin.cast e.symm i)) := by
  subst r
  exact ⟨T,by simpa using h⟩

/-- Exact actual ordinary small-plane proposition. The original
labels and native divisor classes are produced from the actual finite
point center, not from a chosen abstract numerical surface. -/
def OriginalSmallPlaneProposition
    {k : Type u} [Field k] {s : ℕ} (p : Fin s → k × k) : Prop :=
    let I := originalFiniteProjectiveCenter p
    let X := I.blowup
    let β := I.blowupToBase
    let _ : X.Over (Spec (.of k)) := ⟨β ≫ Proj.toSpecCoeff (grade k)⟩
    ∃ (hCart : ∀ i, ((originalPointX₀ (p i).1 (p i).2).ker.comap β).IsEffectiveCartier)
      (hInt : IsIntegral X) (hNoeth : AlgebraicGeometry.IsNoetherian X)
      (hProj : X.IsProjectiveOver k)
      (hFact : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
      (hdim : topologicalKrullDim X ≤ 2),
      let _ : IsIntegral X := hInt
      let _ : AlgebraicGeometry.IsNoetherian X := hNoeth
      let _ : X.IsProjectiveOver k := hProj
      let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
      let H := LineBundleClass.pullback β (originalPlaneHyperplaneClass k)
      let E (i : Fin s) : LineBundleClass X := (mk (hCart i).toInvertibleSheaf)⁻¹
      let N (w : Fin s → ℝ) : ℝ ⊗[ℤ] Additive (LineBundleClass X) :=
        (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul H + ∑ i, (-w i) ⊗ₜ[ℤ] Additive.ofMul (E i)
      let nef (w : Fin s → ℝ) : Prop :=
        ∀ η : CodimensionOnePoint X, 0 ≤ (classIntersectionForm k hdim).baseChange ℝ (N w)
          ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))
      (∀ w, OriginalSmallPlaneUnit w → (OriginalSmallPlaneExactSequence p w ↔ nef w)) ∧
      (∀ w, OriginalSmallPlaneUnit w → OriginalSmallPlaneExactSequence p w →
        (∀ i, ∃ q : ℚ, w i = (q : ℝ)) ∧ OriginalSmallPlaneEveryIntegralScale p w) ∧
      (∀ U : Set (Fin s → ℝ), IsOpen U →
        (∀ w ∈ U, OriginalSmallPlaneUnit w → OriginalSmallPlaneExactSequence p w) →
        ∀ w ∈ U, ¬ OriginalSmallPlaneUnit w)

theorem actual_original_proposition_four_five_on_universal_roster
    {k : Type u} [Field k] {s : ℕ}
    (hs₂ : 2 ≤ s) (hs₉ : s ≤ 9)
    (p : Fin s → k × k) (hp : Function.Injective p)
    (hVG : ∀ (m : Fin s → ℕ) (d : ℕ), planeDim m p d = genericDim m d) :
    OriginalSmallPlaneProposition p := by
  unfold OriginalSmallPlaneProposition
  classical
  intro I X β overX
  let _ : X.Over (Spec (.of k)) := overX
  let π₀ := Proj.toSpecCoeff (grade k)
  let mP (i : Fin s) := originalPointX₀ (p i).1 (p i).2
  have hBase (i : Fin s) : mP i ≫ π₀ = 𝟙 (Spec (.of k)) :=
    originalPointX₀_over_coefficients (p i).1 (p i).2
  have hDistinct : Function.Injective (fun i => mP i (⊥ : PrimeSpectrum k)) := by
    intro i j h
    exact hp (original_point_eq_forces_coordinates (p i).1 (p i).2 (p j).1 (p j).2
      (⊥ : PrimeSpectrum k) (⊥ : PrimeSpectrum k) h)
  have hFC := actual_original_finite_canonical_first_signed_class p hp (fun _ => 0) 0
  dsimp only [FirstClass] at hFC
  obtain ⟨_hD,_hQ,hCart,_hClass⟩ := hFC
  let H := LineBundleClass.pullback β (originalPlaneHyperplaneClass k)
  let E (i : Fin s) : LineBundleClass X := (mk (hCart i).toInvertibleSheaf)⁻¹
  let T₀ : OriginalMarkedPlaneTower k X (β ≫ π₀) (0+s) :=
    OriginalMarkedPlaneTower.step (OriginalMarkedPlaneTower.base (k := k)) mP hBase hDistinct
  let E₀ : Fin (0+s) → LineBundleClass X :=
    Fin.addCases (fun i : Fin 0 => LineBundleClass.pullback β (Fin.elim0 i)) E
  have hR₀ : OriginalMarkedTotalTransformRoster k T₀ H E₀ :=
    OriginalMarkedTotalTransformRoster.step (OriginalMarkedTotalTransformRoster.base (k := k)) hCart
  obtain ⟨T,hR⟩ := roster_reindex (Nat.zero_add s) hR₀
  have hEin : (fun i : Fin s => E₀ (Fin.cast (Nat.zero_add s).symm i)) = E := by
    funext i
    have h : Fin.cast (Nat.zero_add s).symm i = Fin.natAdd 0 i := by
      apply Fin.ext
      simp
    rw [h]
    exact Fin.addCases_right i
  rw [hEin] at hR
  obtain ⟨hInt,hNoeth,hProj,hFact,hdim,hRatNative,hPatch⟩ := actual_original_lemma_four_four hR
  let _ : IsIntegral X := hInt
  let _ : AlgebraicGeometry.IsNoetherian X := hNoeth
  let _ : X.IsProjectiveOver k := hProj
  let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
  let D (a : ℤ) (v : Fin s → ℤ) : LineBundleClass X := H^a * ∏ i,E i ^ (-v i)
  let χ (L : LineBundleClass X) := LineBundleClass.eulerCharBelow k L 3
  let N (w : Fin s → ℝ) : ℝ ⊗[ℤ] Additive (LineBundleClass X) :=
    (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul H + ∑ i,(-w i) ⊗ₜ[ℤ] Additive.ofMul (E i)
  let nef (w : Fin s → ℝ) : Prop := ∀ η : CodimensionOnePoint X,
    0 ≤ (classIntersectionForm k hdim).baseChange ℝ (N w)
      ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))
  have hH0 (a : ℕ) (v : Fin s → ℕ) :
      betti k (D (a : ℤ) (fun i => (v i : ℤ))) 0 = planeDim v p (a+1) :=
    actual_original_ordinary_total_transform_hZero_planeDim p hp hCart a v
  have hEuler (a : ℕ) (v : Fin s → ℕ) :
      χ (D (a : ℤ) (fun i => (v i : ℤ))) =
        (BiranII.tri (a+1) : ℤ) - (BiranII.jetLength v : ℤ) := by
    have hRR : 2*χ (D (a : ℤ) (fun i => (v i : ℤ))) =
        (a : ℤ)*(a : ℤ)+3*(a : ℤ)+2-∑ i,(v i : ℤ)*((v i : ℤ)+1) :=
      actual_original_marked_total_transform_rr_explicit hR _ _
    have hT : 2*BiranII.jetLength v = ∑ i,v i*(v i+1) := by
      rw [BiranII.jetLength,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => BiranII.tri_double (v i)
    have hTz : 2*(BiranII.jetLength v : ℤ) = ∑ i,(v i : ℤ)*((v i : ℤ)+1) := by
      exact_mod_cast hT
    have hTri : 2*(BiranII.tri (a+1) : ℤ) = (a : ℤ)*(a : ℤ)+3*(a : ℤ)+2 := by
      have h := BiranII.tri_double (a+1)
      have hz : 2*(BiranII.tri (a+1) : ℤ) = ((a : ℤ)+1)*((a : ℤ)+1+1) := by
        exact_mod_cast h
      nlinarith only [hz]
    omega
  have hNec (w : Fin s → ℝ) (hw : OriginalSmallPlaneUnit w)
      (hSeq : OriginalSmallPlaneExactSequence p w) : nef w := by
    rcases hSeq with ⟨a,c,hRSeq,hDir,hcrit⟩
    let R (j : ℕ) := Real.sqrt (∑ i,(a j i : ℝ)^2)
    have hR' : Tendsto R atTop atTop := hRSeq
    have hNorm := (original_critical_cutoff_normalization a c (fun j => (hcrit j).1) hR').1
    let dd (j : ℕ) : ℤ := c j
    let mm (j : ℕ) (i : Fin s) : ℤ := a j i
    have hd' : Tendsto (fun j => (dd j : ℝ)/R j) atTop (𝓝 1) := by
      simpa only [dd,Int.cast_natCast] using hNorm
    have hm' (i : Fin s) : Tendsto (fun j => (mm j i : ℝ)/R j) atTop (𝓝 (w i)) := by
      simpa only [mm,Int.cast_natCast] using hDir i
    by_contra hN
    obtain ⟨hBasis,_⟩ := actual_original_marked_total_transform_roster_chi hR
    have hOb : OriginalMarkedQuadraticObstructionCondition k hdim H E :=
      actual_original_quadratic_obstruction_on_total_transform_basis (β ≫ π₀) H E hBasis hProj hdim
    unfold OriginalMarkedQuadraticObstructionCondition at hOb
    obtain ⟨ε,hε,hGap⟩ := hOb R dd mm w hR' hd' hm' hw.2 hN
    have hEq (j : ℕ) : (betti k (D (dd j) (mm j)) 0 : ℝ) =
        max (χ (D (dd j) (mm j)) : ℝ) 0 := by
      have hCut := (hcrit j).2.2
      change planeDim (a j) p (c j+1) = BiranII.tri (c j+1)-BiranII.jetLength (a j) at hCut
      have h0 := hH0 (c j) (a j)
      have hχ := hEuler (c j) (a j)
      have hz : (betti k (D (dd j) (mm j)) 0 : ℤ) = max (χ (D (dd j) (mm j))) 0 := by
        change (betti k (D (c j : ℤ) (fun i => (a j i : ℤ))) 0 : ℤ) =
          max (χ (D (c j : ℤ) (fun i => (a j i : ℤ)))) 0
        omega
      exact_mod_cast hz
    obtain ⟨j,hj,hpos⟩ := (hGap.and (hR'.eventually (eventually_gt_atTop (0 : ℝ)))).exists
    have hg : ε*(R j)^2 ≤ (betti k (D (dd j) (mm j)) 0 : ℝ) -
        max (χ (D (dd j) (mm j)) : ℝ) 0 := hj
    rw [hEq] at hg
    have hεpos : 0 < ε*(R j)^2 := mul_pos hε (pow_pos hpos _)
    linarith only [hg,hεpos]
  have hForward (w : Fin s → ℝ) (hw : OriginalSmallPlaneUnit w) (hN : nef w) :
      OriginalSmallPlaneExactSequence p w ∧
      (∀ i, ∃ q : ℚ, w i = (q : ℝ)) ∧ OriginalSmallPlaneEveryIntegralScale p w := by
    have hW : ∀ i, 0 ≤ w i := fun i => (hw.1 i).le
    have hSum := small_unit_sum hs₉ w hw.2
    have hRat : ∀ i, ∃ q : ℚ, w i = (q : ℝ) := by
      by_cases hh : (∑ i,w i) < 3
      · exact hRatNative w hW hw.2 hN hh
      · obtain ⟨_,he⟩ := hSum.2 (le_antisymm hSum.1 (le_of_not_gt hh))
        intro i
        refine ⟨1/3,?_⟩
        rw [he i]
        norm_num
    obtain ⟨d,m,z,hd,hm,hmw,hIso,hBez⟩ :=
      original_rational_unit_primitive_orders w hW hw.2 hRat
    let dN := d.toNat
    let mN (i : Fin s) := (m i).toNat
    have hdN : (dN : ℤ) = d := Int.toNat_of_nonneg hd.le
    have hdNpos : 0 < dN := by omega
    have hmN (i : Fin s) : (mN i : ℤ) = m i := Int.toNat_of_nonneg (hm i)
    have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
    have hdNR : 0 < (dN : ℝ) := by exact_mod_cast hdNpos
    have hmNR (i : Fin s) : (mN i : ℝ) = (dN : ℝ)*w i := by
      have h1 : (mN i : ℝ) = (m i : ℝ) := by exact_mod_cast hmN i
      have h2 : (dN : ℝ) = (d : ℝ) := by exact_mod_cast hdN
      rw [h1,h2,hmw]
    have hAll (t cutoff : ℕ) : planeExact (fun i => mN i*t) p cutoff := by
      by_cases hsmall : (∑ i,w i) < 3
      · have hSM : (∑ i,m i) < 3*d := by
          have hRsum : (∑ i,(m i : ℝ)) = (d : ℝ)*(∑ i,w i) := by
            simp only [hmw,← Finset.mul_sum]
          have h := mul_lt_mul_of_pos_left hsmall hdR
          have hz : ((∑ i,m i : ℤ) : ℝ) < 3*(d : ℝ) := by
            push_cast
            rw [hRsum]
            nlinarith only [h]
          exact_mod_cast hz
        have hNi := actual_native_rational_total_transform_integral_nef k hdim H E w d m hd hmw hN
        obtain ⟨_hi,_hn,_hp,_hf,hPrim⟩ :=
          actual_original_primitive_nef_isotropic_sections hR d m z hd hIso hBez hSM
        obtain ⟨_,hT⟩ := hPrim hNi
        let v (i : Fin s) := mN i*t
        let a := dN*t
        have ha : (a : ℤ) = d*(t : ℤ) := by
          change ((dN*t : ℕ) : ℤ) = _
          rw [Nat.cast_mul,hdN]
        have hv : (fun i => (v i : ℤ)) = fun i => m i*(t : ℤ) := by
          funext i
          change ((mN i*t : ℕ) : ℤ) = _
          rw [Nat.cast_mul,hmN]
        have hh0 := hH0 a v
        have hhχ := hEuler a v
        rw [ha,hv] at hh0 hhχ
        have h0 : planeDim v p (a+1) = t+1 := hh0.symm.trans (hT t).1
        have hχ : (BiranII.tri (a+1) : ℤ) - (BiranII.jetLength v : ℤ) = (t : ℤ)+1 :=
          hhχ.symm.trans (hT t).2.1
        have hStep := BiranII.tri_step a
        have htLe : t ≤ a := Nat.le_mul_of_pos_left t hdNpos
        have hc : BiranII.critical (BiranII.jetLength v) a := by
          constructor <;> omega
        have hUp : planeExact v p (a+1) := by unfold planeExact; omega
        have hLo : planeExact v p a := by
          by_cases ha₀ : a=0
          · rw [ha₀]
            exact cutoff_zero p v
          · let b := a-1
            have hb : (b : ℤ) = d*(t : ℤ)-1 := by
              change ((a-1 : ℕ) : ℤ) = _
              rw [Int.ofNat_sub (by omega : 1 ≤ a),ha]
              rfl
            have hb' : b+1 = a := by dsimp only [b]; omega
            have hh := hH0 b v
            rw [hb,hv,hb'] at hh
            have hz : planeDim v p a = 0 := hh.symm.trans (hT t).2.2.2.2
            exact hz.trans (Nat.sub_eq_zero_of_le hc.1).symm
        exact ((all_cutoffs_iff hc).mpr ⟨hLo,fun _ => hUp⟩) cutoff
      · obtain ⟨h9,he⟩ := hSum.2 (le_antisymm hSum.1 (le_of_not_gt hsmall))
        let i₀ : Fin s := ⟨0,by omega⟩
        have hAllEq (i : Fin s) : mN i = mN i₀ := by
          have h : (mN i : ℝ) = (mN i₀ : ℝ) := by rw [hmNR i,hmNR i₀,he i,he i₀]
          exact_mod_cast h
        have hv : (fun i => mN i*t) = (fun _ : Fin s => mN i₀*t) := by
          funext i
          rw [hAllEq]
        rw [hv]
        exact same_general_nine h9 p hVG (mN i₀*t) cutoff
    have hAllScales : OriginalSmallPlaneEveryIntegralScale p w := by
      intro v r hr hv cutoff
      let vZ (i : Fin s) := (v i : ℤ)
      have hvZ (i : Fin s) : (vZ i : ℝ) = (r/(d : ℝ))*(m i : ℝ) := by
        change (v i : ℝ) = _
        rw [hv i,hmw i,← mul_assoc,div_mul_cancel₀ _ hdR.ne']
      obtain ⟨q,hq,hvQ⟩ := original_primitive_order_scale_integral m z hBez (r/(d : ℝ)) vZ hvZ
      have hqPos : 0 ≤ q := by
        have h : (0 : ℝ) ≤ (q : ℝ) := by rw [hq]; exact div_nonneg hr hdR.le
        exact_mod_cast h
      let u := q.toNat
      have hu : (u : ℤ) = q := Int.toNat_of_nonneg hqPos
      have hv' : v = fun i => mN i*u := by
        funext i
        have h : (v i : ℤ) = (mN i : ℤ)*(u : ℤ) := by
          rw [hmN,hu,mul_comm]
          exact hvQ i
        exact_mod_cast h
      rw [hv']
      exact hAll u cutoff
    let a (j : ℕ) (i : Fin s) := mN i*(j+1)
    let R (j : ℕ) := Real.sqrt (∑ i,(a j i : ℝ)^2)
    have hVal (j : ℕ) (i : Fin s) :
        (a j i : ℝ) = ((dN : ℝ)*((j : ℝ)+1))*w i := by
      dsimp only [a]
      push_cast
      rw [hmNR]
      ring
    have hRF (j : ℕ) : R j = (dN : ℝ)*((j : ℝ)+1) := by
      have hS : (∑ i,(a j i : ℝ)^2) = ((dN : ℝ)*((j : ℝ)+1))^2 := by
        calc
          _ = ∑ i, ((dN : ℝ)*((j : ℝ)+1))^2*w i^2 := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hVal]
            ring
          _ = _ := by rw [← Finset.mul_sum,hw.2,mul_one]
      change Real.sqrt (∑ i,(a j i : ℝ)^2) = _
      rw [hS,Real.sqrt_sq (by positivity : 0 ≤ (dN : ℝ)*((j : ℝ)+1))]
    have hmono (j : ℕ) : (j : ℝ) ≤ (j : ℝ)+1 := by linarith
    have hTop : Tendsto (fun j : ℕ => (j : ℝ)+1) atTop atTop :=
      tendsto_atTop_mono hmono tendsto_natCast_atTop_atTop
    have hR : Tendsto R atTop atTop := by
      have hRFfun : R = (fun j : ℕ => (dN : ℝ)*((j : ℝ)+1)) := funext hRF
      rw [hRFfun]
      exact (tendsto_const_mul_atTop_of_pos hdNR).mpr hTop
    have hRatio (j : ℕ) (i : Fin s) : (a j i : ℝ)/R j = w i := by
      rw [hRF,hVal]
      apply (div_eq_iff (by positivity : (dN : ℝ)*((j : ℝ)+1) ≠ 0)).mpr
      ring
    have hDir (i : Fin s) : Tendsto (fun j => (a j i : ℝ)/R j) atTop (𝓝 (w i)) := by
      simpa only [hRatio] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => w i) atTop (𝓝 (w i)))
    choose c hc using (fun j : ℕ => BiranII.critical_exists (BiranII.jetLength (a j)))
    refine ⟨⟨a,c,hR,hDir,?_⟩,hRat,hAllScales⟩
    intro j
    exact ⟨hc j,hAll (j+1) (c j),hAll (j+1) (c j+1)⟩
  refine ⟨hCart,hInt,hNoeth,hProj,hFact,hdim,?_,?_,?_⟩
  · intro w hw
    exact ⟨hNec w hw,fun h => (hForward w hw h).1⟩
  · intro w hw h
    exact (hForward w hw (hNec w hw h)).2
  · intro U hU hAll w hw hW
    let V : Set (Fin s → ℝ) := U ∩ {x | ∀ i,0<x i}
    have hV : IsOpen V := hU.inter BiranII.open_pos
    have hNV (x : Fin s → ℝ) (hx : x ∈ V) (_hpos : ∀ i,0≤x i) (hIso : (∑ i,x i^2)=1) :
        nef x := hNec x ⟨hx.2,hIso⟩ (hAll x hx.1 ⟨hx.2,hIso⟩)
    have h := (hPatch hs₂ V hV hNV w ⟨hw,hW.1⟩ (fun i=> (hW.1 i).le) hW.2).1
    have hle := (small_unit_sum hs₉ w hW.2).1
    exact (not_lt_of_ge hle) h

end
end BiranII.JointOrdinary
