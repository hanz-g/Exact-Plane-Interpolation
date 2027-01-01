import BiranIIActualOriginalDisjointOuterMarkedSignedClasses
import BiranIIActualOriginalOrdinaryRealNefPlaneBound
import BiranIIActualOriginalLemmaFourFour
import BiranIIOriginalFiniteTwoStageRealIntersection
import TauCeti.AlgebraicGeometry.CartierDivisor.Excision

/-! Corollary 4.7: the two-stage actual outer blowup and the combined
ordinary marked plane have the same real nef condition, using the
same labelled total transforms. Compare every actual prime under
the actual scheme isomorphism, with the two verified Chow pairing
formulas. No lattice-only nef surrogate or selected subset of
prime divisors is used. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
open BiranII.OriginalFiniteTwoStageSignedPicardIntersection
open BiranII.OriginalFiniteTwoStageRealIntersection
open BiranII.OriginalFiniteSecondMarkedSmoothGeometry
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance 2100] Field.toCommRing
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_disjoint_outer_real_nef_iff
    {k : Type u} [Field k] [CharZero k]
    {A B : Type u} [Fintype A] [Fintype B] {s : ℕ}
    (p : A ⊕ B → k × k) (hp : Function.Injective p) (σ : A ⊕ B ≃ Fin s) :
    let p₀ : A → k × k := fun i => p (.inl i)
    let pF : Fin s → k × k := p ∘ σ.symm
    let I := originalFiniteProjectiveCenter p₀
    let P := originalFiniteProjectiveCenter pF
    ∀ (q : B → (Spec (.of k) ⟶ I.blowup))
      (_hq : ∀ j, q j ≫ I.blowupToBase = originalPointX₀ (p (.inr j)).1 (p (.inr j)).2)
      (_hqGround : ∀ j, q j ≫ originalGlobalFirstGround p₀ = 𝟙 (Spec (.of k)))
      (_hqInj : Function.Injective (fun j => q j (⊥ : PrimeSpectrum k))),
      let L : I.blowup.IdealSheafData := ⨅ j, (q j).ker
      let X := L.blowup
      let Z := P.blowup
      let _ : X.Over (Spec (.of k)) := ⟨L.blowupToBase ≫ originalGlobalFirstGround p₀⟩
      let _ : Z.Over (Spec (.of k)) := ⟨P.blowupToBase ≫ Proj.toSpecCoeff (grade k)⟩
      ∃ (hCart₁ : ∀ i, ((originalPointX₀ (p₀ i).1 (p₀ i).2).ker.comap I.blowupToBase).IsEffectiveCartier)
        (hCart₂ : ∀ j, ((q j).ker.comap L.blowupToBase).IsEffectiveCartier)
        (hCartP : ∀ t, ((originalPointX₀ (pF t).1 (pF t).2).ker.comap P.blowupToBase).IsEffectiveCartier)
        (hIntX : IsIntegral X) (hNoethX : AlgebraicGeometry.IsNoetherian X) (hProjX : X.IsProjectiveOver k)
        (hFactX : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
        (hDimX : topologicalKrullDim X ≤ 2)
        (hIntZ : IsIntegral Z) (hNoethZ : AlgebraicGeometry.IsNoetherian Z)
        (hProjZ : Z.IsProjectiveOver k)
        (hFactZ : ∀ x : Z, UniqueFactorizationMonoid (Z.presheaf.stalk x))
        (hDimZ : topologicalKrullDim Z ≤ 2),
        let _ : IsIntegral X := hIntX
        let _ : AlgebraicGeometry.IsNoetherian X := hNoethX
        let _ : X.IsProjectiveOver k := hProjX
        let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFactX
        let _ : IsIntegral Z := hIntZ
        let _ : AlgebraicGeometry.IsNoetherian Z := hNoethZ
        let _ : Z.IsProjectiveOver k := hProjZ
        let _ : ∀ x : Z, UniqueFactorizationMonoid (Z.presheaf.stalk x) := hFactZ
        let H := LineBundleClass.pullback P.blowupToBase (originalPlaneHyperplaneClass k)
        let E (t : Fin s) : LineBundleClass Z := (mk (hCartP t).toInvertibleSheaf)⁻¹
        ∀ (a : A → ℝ) (b : B → ℝ),
          let w (t : Fin s) := Sum.elim a b (σ.symm t)
          (∀ η : CodimensionOnePoint X, 0 ≤ (classIntersectionForm k hDimX).baseChange ℝ
            (originalFiniteTwoStageRealClass p₀ q hCart₁ hCart₂ 1 a b)
            ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) ↔
          (∀ ξ : CodimensionOnePoint Z, 0 ≤ (classIntersectionForm k hDimZ).baseChange ℝ
            ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul H + ∑ t, (-w t) ⊗ₜ[ℤ] Additive.ofMul (E t))
            ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass ξ))) := by
  classical
  intro p₀ pF I P q hq hqGround hqInj L X Z ovX ovZ
  let _ : X.Over (Spec (.of k)) := ovX
  let _ : Z.Over (Spec (.of k)) := ovZ
  have hp₀ : Function.Injective p₀ := fun _ _ h => Sum.inl.inj (hp h)
  have hpF : Function.Injective pF := hp.comp σ.symm.injective
  obtain ⟨hIntX,hProjX,hFactX,hDimX,hCart₁,hCart₂,hPairX⟩ :=
    actual_original_finite_two_stage_real_intersection p₀ hp₀ q hqGround hqInj
  let πX := L.blowupToBase ≫ originalGlobalFirstGround p₀
  have hGeomX := actual_original_finite_second_marked_smooth_geometry p₀ hp₀ q hqGround hqInj
  let _ : IsProper πX := hGeomX.2.1
  let _ : SmoothOfRelativeDimension 2 πX := hGeomX.2.2
  let _ : IsIntegral X := hIntX
  let _ : X.IsProjectiveOver k := hProjX
  have hNoethX : AlgebraicGeometry.IsNoetherian X :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian πX
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace πX }
  let _ : AlgebraicGeometry.IsNoetherian X := hNoethX
  let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFactX
  obtain ⟨hCartP,_T,hR⟩ := actual_original_ordinary_plane_total_transform_roster pF hpF
  obtain ⟨hIntZ,hNoethZ,hProjZ,hFactZ,hDimZ,_hRational,_hPatch⟩ := actual_original_lemma_four_four hR
  let _ : IsIntegral Z := hIntZ
  let _ : AlgebraicGeometry.IsNoetherian Z := hNoethZ
  let _ : Z.IsProjectiveOver k := hProjZ
  let _ : ∀ x : Z, UniqueFactorizationMonoid (Z.presheaf.stalk x) := hFactZ
  obtain ⟨hBasis,_⟩ := actual_original_marked_total_transform_roster_chi hR
  obtain ⟨e,_he,hClass⟩ :=
    actual_original_disjoint_outer_marked_signed_classes p hp σ q hq hCart₁ hCartP hCart₂
  refine ⟨hCart₁,hCart₂,hCartP,hIntX,hNoethX,hProjX,hFactX,hDimX,hIntZ,hNoethZ,hProjZ,hFactZ,hDimZ,?_⟩
  intro intX noethX projX factX intZ noethZ projZ factZ H E a b w
  let NX := originalFiniteTwoStageRealClass p₀ q hCart₁ hCart₂ 1 a b
  let NZ : ℝ ⊗[ℤ] Additive (LineBundleClass Z) :=
    (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul H + ∑ t, (-w t) ⊗ₜ[ℤ] Additive.ofMul (E t)
  let f : CodimensionOnePoint X ≃ CodimensionOnePoint Z := CodimensionOnePoint.isoCongr e
  let BX := (classIntersectionForm k hDimX).baseChange ℝ
  let BZ := (classIntersectionForm k hDimZ).baseChange ℝ
  obtain ⟨hBij,_hPair,_hRR⟩ :=
    actual_original_total_transform_pairing_rr (Z ↘ Spec (.of k)) H E hBasis
  have hValue (η : CodimensionOnePoint X) :
      BX NX ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η)) =
        BZ NZ ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass (f η))) := by
    obtain ⟨⟨d,m⟩,hGen⟩ := hBij.surjective (primeDivisorClass (f η))
    have hPrimeZ : primeDivisorClass (f η) = H^d * ∏ t,E t ^ (-m t) := hGen.symm
    let m₁ (i : A) := m (σ (.inl i))
    let m₂ (j : B) := m (σ (.inr j))
    have hZ : primeDivisorClass (f η) =
        LineBundleClass.pullback P.blowupToBase (originalPlaneHyperplaneClass k)^d *
          ∏ t, mk (hCartP t).toInvertibleSheaf ^ m t := by
      simpa only [H,E,inv_zpow',neg_neg] using hPrimeZ
    have hw (t : Fin s) : Sum.elim m₁ m₂ (σ.symm t) = m t := by
      have h : Sum.elim m₁ m₂ (σ.symm t) = m (σ (σ.symm t)) := by
        change Sum.elim (fun i => m (σ (.inl i))) (fun j => m (σ (.inr j))) (σ.symm t) = _
        cases σ.symm t <;> rfl
      exact h.trans (congrArg m (σ.apply_symm_apply t))
    have hC := hClass d m₁ m₂
    simp only [hw] at hC
    have hPrimeX : primeDivisorClass η =
        originalFiniteTwoStageSignedClass p₀ q hCart₁ hCart₂ d m₁ m₂ := by
      calc
        _ = LineBundleClass.pullback e.hom (primeDivisorClass (f η)) :=
          (pullback_primeDivisorClass_mapOfIsOpenImmersion e.hom η).symm
        _ = _ := (congrArg (LineBundleClass.pullback e.hom) hZ).trans hC
    have hSum : (∑ t,w t*(m t : ℝ)) =
        (∑ i,a i*(m₁ i : ℝ)) + ∑ j,b j*(m₂ j : ℝ) := by
      rw [← σ.sum_comp (fun t => w t*(m t : ℝ)),Fintype.sum_sum_type]
      simp only [w,m₁,m₂,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    have hx : BX NX ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul
        (originalFiniteTwoStageSignedClass p₀ q hCart₁ hCart₂ d m₁ m₂)) =
        1*(d : ℝ) - (∑ i,a i*(m₁ i : ℝ)) - ∑ j,b j*(m₂ j : ℝ) :=
      hPairX 1 a b d m₁ m₂
    have hz : BZ NZ ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (H^d * ∏ t,E t ^ (-m t))) =
        (d : ℝ) - ∑ t,w t*(m t : ℝ) :=
      actual_native_total_transform_real_pairing H E hBasis hDimZ w d m
    rw [hPrimeX,hx,hPrimeZ,hz,hSum]
    ring
  constructor
  · intro h ξ
    let η := f.symm ξ
    have hη : 0 ≤ BX NX ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η)) := h η
    rw [hValue η,show f η = ξ from f.apply_symm_apply ξ] at hη
    exact hη
  · intro h η
    have hη : 0 ≤ BZ NZ ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass (f η))) := h (f η)
    rw [← hValue η] at hη
    exact hη

end
end BiranII.JointOrdinary
