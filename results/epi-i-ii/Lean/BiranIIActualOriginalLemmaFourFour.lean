import BiranIIActualOriginalMarkedTotalTransformChi
import BiranIIActualNativeRealNefSectionNonnegative
import BiranIIOriginalSmallUnitIrrationalRRWitness
import BiranIIOriginalRationalSmallPatchSum

/-! Paper II, Lemma 4.4 on any literal same actual marked plane blowup tower, including
infinitely near centers. Actual total-transform classes, native Chow real nefness, exact signed
RR and actual H² vanishing imply rationality; the relative-open statement follows from the
genuine two-coordinate unit-sphere path. The canonical numerical line class is the literal
marked class D(-3;-1,...,-1). -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open EPI.Incidence.Coble.GeometricNef
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_original_lemma_four_four
    {k : Type u} [Field k] {X : Scheme.{u}} {π : X ⟶ Spec (.of k)} {n : ℕ}
    {T : OriginalMarkedPlaneTower k X π n}
    {H : LineBundleClass X} {E : Fin n → LineBundleClass X}
    (hRoster : OriginalMarkedTotalTransformRoster k T H E) :
    let _ : X.Over (Spec (.of k)) := ⟨π⟩
    ∃ (hInt : IsIntegral X) (hNoeth : AlgebraicGeometry.IsNoetherian X)
      (hProj : X.IsProjectiveOver k)
      (hFact : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
      (hDim : topologicalKrullDim X ≤ 2),
      let _ : IsIntegral X := hInt
      let _ : AlgebraicGeometry.IsNoetherian X := hNoeth
      let _ : X.IsProjectiveOver k := hProj
      let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
      let D (d : ℤ) (m : Fin n → ℤ) : LineBundleClass X := H^d * ∏ i, E i ^ (-m i)
      let N (w : Fin n → ℝ) : ℝ ⊗[ℤ] Additive (LineBundleClass X) :=
        (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul H + ∑ i, (-w i) ⊗ₜ[ℤ] Additive.ofMul (E i)
      let nef (w : Fin n → ℝ) : Prop :=
        ∀ η : CodimensionOnePoint X, 0 ≤ (classIntersectionForm k hDim).baseChange ℝ (N w)
          ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))
      (∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → (∑ i,(w i)^2) = 1 →
        nef w → (∑ i,w i) < 3 → ∀ i, ∃ q : ℚ, w i = (q : ℝ)) ∧
      (2 ≤ n → ∀ U : Set (Fin n → ℝ), IsOpen U →
        (∀ w ∈ U, (∀ i, 0 ≤ w i) → (∑ i,(w i)^2) = 1 → nef w) →
        ∀ w ∈ U, (∀ i, 0 ≤ w i) → (∑ i,(w i)^2) = 1 →
        3 < (∑ i,w i) ∧
          0 < (classIntersectionForm k hDim).baseChange ℝ (N w)
            ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (D (-3) (fun _ => -1)))) := by
  classical
  intro overX
  let _ : X.Over (Spec (.of k)) := overX
  obtain ⟨hBasis,_hχABC⟩ := actual_original_marked_total_transform_roster_chi hRoster
  have hGeom := hBasis
  unfold OriginalTotalTransformBasisInput at hGeom
  obtain ⟨hInt,hProper,hSmooth,hProj,_hGen,_hSelf,_hCross,_hDiag,_hOther,hTwo⟩ := hGeom
  let _ : IsIntegral X := hInt
  let _ : IsProper π := hProper
  let _ : SmoothOfRelativeDimension 2 π := hSmooth
  let _ : Smooth π := SmoothOfRelativeDimension.smooth 2 π
  let _ : X.IsProjectiveOver k := hProj
  have hNoeth : AlgebraicGeometry.IsNoetherian X :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian π
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace π }
  let _ : AlgebraicGeometry.IsNoetherian X := hNoeth
  have hFact (x : X) : UniqueFactorizationMonoid (X.presheaf.stalk x) := by
    let _ := isRegularLocalRing_stalk_of_smooth π x
    infer_instance
  let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
  have hDim : topologicalKrullDim X ≤ 2 :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension π (n := 2)).le
  let D (d : ℤ) (m : Fin n → ℤ) : LineBundleClass X := H^d * ∏ i, E i ^ (-m i)
  let N (w : Fin n → ℝ) : ℝ ⊗[ℤ] Additive (LineBundleClass X) :=
    (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul H + ∑ i, (-w i) ⊗ₜ[ℤ] Additive.ofMul (E i)
  let B := (classIntersectionForm k hDim).baseChange ℝ
  let nef (w : Fin n → ℝ) : Prop :=
    ∀ η : CodimensionOnePoint X, 0 ≤ B (N w)
      ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))
  obtain ⟨_hBij,hPair,_hRR⟩ := actual_original_total_transform_pairing_rr π H E hBasis
  have hPair' (d d' : ℤ) (v v' : Fin n → ℤ) :
      classIntersectionNumber k X (D d v) (D d' v') = d*d' - ∑ i, v i*v' i :=
    hPair d d' v v'
  have hPairReal (w : Fin n → ℝ) (a : ℤ) (b : Fin n → ℤ) :
      B (N w) ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (D a b)) =
        (a : ℝ) - ∑ i,w i*(b i : ℝ) := by
    let C := D a b
    have hOne : D 1 (fun _ => 0) = H := by simp [D]
    have hH : classIntersectionNumber k X H C = a := by
      have h := hPair' 1 a (fun _ => 0) b
      rw [hOne] at h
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
      rw [hUnit,hSum] at h
      simpa using h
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
      ∑ i, (-w i) ⊗ₜ[ℤ] Additive.ofMul (E i)) = _
    have hFSum : (∑ i, f ((-w i) ⊗ₜ[ℤ] Additive.ofMul (E i))) =
        ∑ i, (-w i)*(b i : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hEval,hE]
    rw [map_add,map_sum,hFSum,hEval,hH]
    simp only [one_mul,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]
  let χ (L : LineBundleClass X) := LineBundleClass.eulerCharBelow k L 3
  have hRat (w : Fin n → ℝ) (hW : ∀ i, 0 ≤ w i) (hIso : (∑ i,(w i)^2) = 1)
      (hN : nef w) (hSmall : (∑ i,w i) < 3) (i : Fin n) : ¬ Irrational (w i) := by
    intro hIrr
    obtain ⟨d,m,hd,hNeg,hRRpos⟩ := original_small_unit_irrational_rr_witness w hW hIso hSmall i hIrr
    have hRR : 2*χ (D d m) = d*d+3*d+2-∑ j,m j*(m j+1) :=
      actual_original_marked_total_transform_rr_explicit hRoster d m
    have hRRreal := congrArg (fun a : ℤ => (a : ℝ)) hRR
    push_cast at hRRreal
    have hSum : (∑ j, (m j : ℝ)*((m j : ℝ)+1)) =
        ∑ j, ((m j : ℝ)^2+(m j : ℝ)) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hSum] at hRRreal
    have hχreal : 0 < (χ (D d m) : ℝ) := by nlinarith only [hRRpos,hRRreal]
    have hχ : 0 < χ (D d m) := by exact_mod_cast hχreal
    obtain ⟨Q,hQ⟩ := LineBundleClass.mk_surjective (D d m)
    have hQclass : mk Q = H^d * ∏ j,E j ^ (-m j) := hQ
    have hQTwo := hTwo d hd m Q hQclass
    have hBettiTwo : betti k (D d m) 2 = 0 := by
      rw [← hQ,betti_mk]
      let _ : Subsingleton (Cohomology Q.obj 2) := hQTwo
      exact Module.finrank_zero_of_subsingleton
    have hEuler := surface_euler k (D d m)
    change χ (D d m) = (betti k (D d m) 0 : ℤ) -
      betti k (D d m) 1 + betti k (D d m) 2 at hEuler
    rw [hBettiTwo] at hEuler
    have hSec : 0 < betti k (D d m) 0 := by omega
    have hNefL : 0 ≤ B (N w) ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (D d m)) :=
      actual_native_real_nef_section_nonnegative k hDim (N w) hN (D d m) hSec
    rw [hPairReal] at hNefL
    exact (not_lt_of_ge hNefL) hNeg
  refine ⟨hInt,hNoeth,hProj,hFact,hDim,?_,?_⟩
  · intro w hW hIso hN hSmall i
    exact exists_rat_of_not_irrational (hRat w hW hIso hN hSmall i)
  · intro hn U hU hNU w hw hW hIso
    have hS : 3 < ∑ j,w j :=
      original_rational_small_patch_sum_gt_three hn U hU
        (fun v hv hVW hVI hVS j => hRat v hVW hVI (hNU v hv hVW hVI) hVS j)
        w hw hW hIso
    refine ⟨hS,?_⟩
    change 0 < B (N w) ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (D (-3) (fun _ => -1)))
    rw [hPairReal]
    have hSneg : (∑ j,w j*((-1 : ℤ) : ℝ)) = -(∑ j,w j) := by
      simp only [Int.cast_neg,Int.cast_one,mul_neg,mul_one,Finset.sum_neg_distrib]
    rw [hSneg]
    norm_num
    linarith

end
end BiranII.JointOrdinary
