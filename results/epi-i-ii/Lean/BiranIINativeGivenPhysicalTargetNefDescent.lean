import BiranIINativeGivenPhysicalTargetMarkedBlowup
import BiranIINativeAlgClosedMarkedNefDescent
import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf

/-! One actual original target marking on the supplied physical
geometric P. Strengthen its actual lifted-mark packet with the full
native real signed class pullback and all three original curve tests
over the original target field. No equality of real classes, properness
of the blowup, or old-line semilinear invariance is postulated: the
input detector on the very same physical lifted blowup remains explicit. -/
namespace BiranII.NativeGivenPhysicalTargetNefDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeRealPicardCurveReadback
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u v w

theorem actual_native_given_physical_target_nef_descent
    (k K : Type u) [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    {Y P : Scheme.{u}} (π : Y ⟶ Spec (.of k)) [IsProper π]
    (s : P ⟶ Spec (.of K)) (f : P ⟶ Y)
    (H : IsPullback f s π (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    {ι : Type v} {Marks : ι → Type w} [Fintype (Σ i, Marks i)]
    (m : (Σ i, Marks i) → (Spec (.of k) ⟶ Y))
    (hbase : ∀ i, m i ≫ π = 𝟙 _) (hDistinct : Function.Injective m) :
    let a := Spec.map (CommRingCat.ofHom (algebraMap k K))
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    ∃ (hCart : ∀ i, ((m i).ker.comap I.blowupToBase).IsEffectiveCartier)
      (m' : (Σ i, Marks i) → (Spec (.of K) ⟶ P)),
      let J : P.IdealSheafData := ⨅ i, (m' i).ker
      ∃ (hI : J = I.comap f)
        (hCart' : ∀ i, ((m' i).ker.comap J.blowupToBase).IsEffectiveCartier),
        let b := I.blowupMapOfEq hI
        (∀ i, m' i ≫ f = a ≫ m i ∧ m' i ≫ s = 𝟙 _ ∧
          IsPullback (m' i) a f (m i) ∧ IsClosedImmersion (m' i) ∧
          (m' i).ker = (m i).ker.comap f) ∧
        Pairwise (fun i j => Disjoint ((m' i).ker.support : Set P)
          ((m' j).ker.support : Set P)) ∧
        (∀ m'' : (Σ i, Marks i) → (Spec (.of K) ⟶ P),
          (∀ i, m'' i ≫ f = a ≫ m i) → (∀ i, m'' i ≫ s = 𝟙 _) → m'' = m') ∧
        IsPullback J.blowupToBase b f I.blowupToBase ∧
        IsPullback b (J.blowupToBase ≫ s) (I.blowupToBase ≫ π) a ∧
        b ≫ I.blowupToBase = J.blowupToBase ≫ f ∧
        (∀ i, ((m i).ker.comap I.blowupToBase).comap b =
          (m' i).ker.comap J.blowupToBase) ∧
        (∀ i, TauCeti.AlgebraicGeometry.LineBundleClass.pullback b
          (mk (hCart i).toInvertibleSheaf) = mk (hCart' i).toInvertibleSheaf) ∧
        (∀ (D₀ : NativeRealPic Y) (n : (Σ i, Marks i) → ℝ),
          let D : NativeRealPic I.blowup :=
            nativeRealPicPullback I.blowupToBase D₀ +
              ∑ i, n i ⊗ₜ[ℤ] Additive.ofMul (mk (hCart i).toInvertibleSheaf)
          let DK : NativeRealPic J.blowup :=
            nativeRealPicPullback J.blowupToBase (nativeRealPicPullback f D₀) +
              ∑ i, n i ⊗ₜ[ℤ] Additive.ofMul (mk (hCart' i).toInvertibleSheaf)
          nativeRealPicPullback b D = DK ∧
          ∀ (OldStrict : Prop) (InnerStrict : ι → Prop),
          (∀ {C : Scheme.{u}} (p : C ⟶ Spec (.of K))
            [IsIntegral C] [IsProper p] [TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 p]
            (g : C ⟶ J.blowup) [IsClosedImmersion g],
            g ≫ J.blowupToBase ≫ s = p → topologicalKrullDim C = 1 →
            letI : C.Over (Spec (.of K)) := ⟨p⟩
            letI : IsProper (C ↘ Spec (.of K)) := inferInstanceAs (IsProper p)
            letI : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 (C ↘ Spec (.of K)) :=
              inferInstanceAs (TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 p)
            0 ≤ nativeRealCurveDegree K g DK ∧
            (OldStrict → (∀ a, 0 < n a) → 0 < nativeRealCurveDegree K g DK) ∧
            ∀ i : ι, InnerStrict i → nativeRealCurveDegree K g DK = 0 →
              ∀ a : Marks i, nativeRealCurveDegree K g
                ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (mk (hCart' ⟨i,a⟩).toInvertibleSheaf)) = 0) →
          ∀ {C : Scheme.{u}} (p : C ⟶ Spec (.of k))
            [IsIntegral C] [IsProper p] [TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 p]
            (g : C ⟶ I.blowup) [IsClosedImmersion g],
            g ≫ I.blowupToBase ≫ π = p → topologicalKrullDim C = 1 →
            letI : C.Over (Spec (.of k)) := ⟨p⟩
            letI : IsProper (C ↘ Spec (.of k)) := inferInstanceAs (IsProper p)
            letI : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
              inferInstanceAs (TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 p)
            0 ≤ nativeRealCurveDegree k g D ∧
            (OldStrict → (∀ a, 0 < n a) → 0 < nativeRealCurveDegree k g D) ∧
            ∀ i : ι, InnerStrict i → nativeRealCurveDegree k g D = 0 →
              ∀ a : Marks i, nativeRealCurveDegree k g
                ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (mk (hCart ⟨i,a⟩).toInvertibleSheaf)) = 0) := by
  classical
  intro a I
  obtain ⟨hCart,m',hI,hCart',hMarks,hd,hUnique,hBl,hTot,hB,hEx,hCls⟩ :=
    BiranII.NativeGivenPhysicalTargetMarkedBlowup.actual_native_given_physical_target_marked_blowup
      k K π s f H m hbase hDistinct
  let J : P.IdealSheafData := ⨅ i, (m' i).ker
  let b := I.blowupMapOfEq hI
  refine ⟨hCart,m',hI,hCart',hMarks,hd,hUnique,hBl,hTot,hB,hEx,hCls,?_⟩
  intro D₀ n D DK
  have hBase : nativeRealPicPullback b (nativeRealPicPullback I.blowupToBase D₀) =
      nativeRealPicPullback J.blowupToBase (nativeRealPicPullback f D₀) := by
    calc
      _ = nativeRealPicPullback (b ≫ I.blowupToBase) D₀ :=
        (congrArg (fun L : NativeRealPic Y →ₗ[ℝ] NativeRealPic J.blowup => L D₀)
          (actual_native_real_pic_pullback_comp b I.blowupToBase)).symm
      _ = nativeRealPicPullback (J.blowupToBase ≫ f) D₀ :=
        congrArg (fun g : J.blowup ⟶ Y => nativeRealPicPullback g D₀) hB
      _ = _ := congrArg (fun L : NativeRealPic Y →ₗ[ℝ] NativeRealPic J.blowup => L D₀)
        (actual_native_real_pic_pullback_comp J.blowupToBase f)
  have hClsRead (i : Σ i, Marks i) : TauCeti.AlgebraicGeometry.LineBundleClass.pullback b
      (mk (hCart i).toInvertibleSheaf) = mk (hCart' i).toInvertibleSheaf := hCls i
  have hSum : nativeRealPicPullback b
      (∑ i, n i ⊗ₜ[ℤ] Additive.ofMul (mk (hCart i).toInvertibleSheaf)) =
        ∑ i, n i ⊗ₜ[ℤ] Additive.ofMul (mk (hCart' i).toInvertibleSheaf) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [nativeRealPicPullback,LinearMap.baseChange_tmul,
      Scheme.Hom.picardPullbackLinearMap_ofMul]
    exact congrArg (fun L : TauCeti.AlgebraicGeometry.LineBundleClass J.blowup =>
      n i ⊗ₜ[ℤ] Additive.ofMul L) (hClsRead i)
  have hClass : nativeRealPicPullback b D = DK := by
    change nativeRealPicPullback b
      (nativeRealPicPullback I.blowupToBase D₀ +
        ∑ i, n i ⊗ₜ[ℤ] Additive.ofMul (mk (hCart i).toInvertibleSheaf)) =
      nativeRealPicPullback J.blowupToBase (nativeRealPicPullback f D₀) +
        ∑ i, n i ⊗ₜ[ℤ] Additive.ofMul (mk (hCart' i).toInvertibleSheaf)
    rw [map_add,hBase,hSum]
  refine ⟨hClass,?_⟩
  intro OldStrict InnerStrict
  let _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian π
  let _ : IsProper I.blowupToBase := I.isProper_blowupToBase_of_isLocallyNoetherian
  let _ : IsProper (I.blowupToBase ≫ π) := inferInstance
  exact BiranII.NativeAlgClosedMarkedNefDescent.actual_native_algclosed_marked_nef_descent
    k K (I.blowupToBase ≫ π) (J.blowupToBase ≫ s) b hTot n D DK hClass
    (fun i => mk (hCart i).toInvertibleSheaf) (fun i => mk (hCart' i).toInvertibleSheaf)
    hClsRead OldStrict InnerStrict

end
end BiranII.NativeGivenPhysicalTargetNefDescent
