import BiranIINativeClosedCurveKernelDegree
import BiranIINativeMarkedStrictOldCurvePositivity

/-! Transfer the original formal-family all-ideal specialization
to genuine geometric-generic curves of the SAME native marked
blowup. The relative real class and each exceptional primitive
class are compared through the actual model isomorphism. Strict-old
positivity follows from the proven original base-degree detector
and actual disjoint marked exceptional positivity, and strict-inner
zero degrees retain each own labelled exceptional ideal. -/
namespace BiranII.NativeGeometricMarkedNefFromFormalSpecialization
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeRealPicardCurveReadback BiranII.NativeClosedCurveKernelDegree
open BiranII.NativeMarkedStrictOldCurvePositivity
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u w w'
theorem actual_native_geometric_marked_nef_from_formal_specialization
    (K : Type u) [Field K] {XK X G T Y : Scheme.{u}}
    [IsLocallyNoetherian T] (rK : XK ⟶ Spec (CommRingCat.of K))
    (rT : T ⟶ Spec (CommRingCat.of K))
    (jGeom : XK ⟶ X) (jA : X ⟶ G) (fY : G ⟶ Y)
    (q : T ⟶ Y) [IsAffineHom q]
    (aY : LineBundleClass Y) (hAY : aY.IsAmple)
    {ι : Type w} {Marks : ι → Type w'} [Fintype (Σ i, Marks i)]
    (m : (Σ i, Marks i) → (Spec (CommRingCat.of K) ⟶ T))
    (hd : Pairwise fun a b => Disjoint ((m a).ker.support : Set ↥T) ((m b).ker.support : Set ↥T)) :
    let I : T.IdealSheafData := ⨅ a, (m a).ker
    let β := I.blowupToBase
    let jK := jGeom ≫ jA
    ∀ (eK : XK ≅ I.blowup)
      (hCart : ∀ a, ((m a).ker.comap β).IsEffectiveCartier),
      eK.hom ≫ β ≫ rT = rK →
      eK.hom ≫ β ≫ q = jK ≫ fY →
      ∀ (H : (Σ i, Marks i) → LineBundleClass G)
        (Drel : NativeRealPic G) (D₀ : NativeRealPic Y) (n : (Σ i, Marks i) → ℝ),
        let DK : NativeRealPic I.blowup := nativeRealPicPullback (β ≫ q) D₀ +
          ∑ a, n a ⊗ₜ[ℤ] Additive.ofMul (mk (hCart a).toInvertibleSheaf)
        nativeRealPicPullback jK Drel = nativeRealPicPullback eK.hom DK →
        (∀ a, LineBundleClass.pullback jK (H a) =
          LineBundleClass.pullback eK.hom (mk (hCart a).toInvertibleSheaf)) →
        ∀ (OldStrict : Prop) (InnerStrict : ι → Prop),
        (∀ (J : XK.IdealSheafData) [IsIntegral J.subscheme] (_hDim : topologicalKrullDim J.subscheme = 1),
          let pJ := J.subschemeι ≫ rK
          ∃ (hPJ : IsProper pJ) (hDJ : RelativeDimensionLE 1 pJ),
            letI : J.subscheme.Over (Spec (CommRingCat.of K)) := ⟨pJ⟩
            letI : IsProper (J.subscheme ↘ Spec (CommRingCat.of K)) := hPJ
            letI : RelativeDimensionLE 1 (J.subscheme ↘ Spec (CommRingCat.of K)) := hDJ
            let D := nativeRealPicPullback jA Drel
            0 ≤ nativeRealCurveDegree K (J.subschemeι ≫ jGeom) D ∧
            (OldStrict →
              nativeRealCurveDegree K (J.subschemeι ≫ jGeom) D = 0 →
              ∀ A : NativeRealPic Y,
                nativeRealCurveDegree K (J.subschemeι ≫ jGeom)
                  (nativeRealPicPullback jA (nativeRealPicPullback fY A)) = 0) ∧
            (∀ i, InnerStrict i →
              nativeRealCurveDegree K (J.subschemeι ≫ jGeom) D = 0 →
              ∀ a : Marks i,
                nativeRealCurveDegree K (J.subschemeι ≫ jGeom)
                  (nativeRealPicPullback jA
                    ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (H ⟨i,a⟩))) = 0)) →
        ∀ {C : Scheme.{u}} (p : C ⟶ Spec (CommRingCat.of K))
          [IsIntegral C] [IsProper p] [RelativeDimensionLE 1 p]
          (f : C ⟶ I.blowup) [IsClosedImmersion f],
          f ≫ β ≫ rT = p → topologicalKrullDim C = 1 →
          letI : C.Over (Spec (CommRingCat.of K)) := ⟨p⟩
          letI : IsProper (C ↘ Spec (CommRingCat.of K)) := inferInstanceAs (IsProper p)
          letI : RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of K)) :=
            inferInstanceAs (RelativeDimensionLE 1 p)
          0 ≤ nativeRealCurveDegree K f DK ∧
          (OldStrict → (∀ a, 0 < n a) → 0 < nativeRealCurveDegree K f DK) ∧
          ∀ i : ι, InnerStrict i → nativeRealCurveDegree K f DK = 0 →
            ∀ a : Marks i,
              nativeRealCurveDegree K f ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul
                (mk (hCart ⟨i,a⟩).toInvertibleSheaf)) = 0 := by
  classical
  intro I β jK eK hCart hGround hBase H Drel D₀ n DK hClass hH OldStrict InnerStrict hSpec
    C p hInt hP hD f hClosed hf hDim
  let f0 : C ⟶ XK := f ≫ eK.inv
  let _ : IsClosedImmersion f0 := inferInstanceAs (IsClosedImmersion (f ≫ eK.inv))
  have hE : f0 ≫ eK.hom = f := by simp only [f0,Category.assoc,eK.inv_hom_id,Category.comp_id]
  have hf0 : f0 ≫ rK = p := by
    calc
      _ = f0 ≫ eK.hom ≫ β ≫ rT := congrArg (fun u => f0 ≫ u) hGround.symm
      _ = (f0 ≫ eK.hom) ≫ β ≫ rT := (Category.assoc _ _ _).symm
      _ = f ≫ β ≫ rT := congrArg (fun u : C ⟶ I.blowup => u ≫ β ≫ rT) hE
      _ = _ := hf
  let J := f0.ker
  let pJ := J.subschemeι ≫ rK
  obtain ⟨hIntJ,_hPJ,_hDJ,hDimJ,hKernel⟩ :=
    actual_native_closed_curve_kernel_degree K p rK hDim f0 hf0
  let _ : IsIntegral J.subscheme := hIntJ
  let _ : C.Over (Spec (CommRingCat.of K)) := ⟨p⟩
  let _ : J.subscheme.Over (Spec (CommRingCat.of K)) := ⟨pJ⟩
  let _ : IsProper (C ↘ Spec (CommRingCat.of K)) := hP
  let _ : RelativeDimensionLE 1 (C ↘ Spec (CommRingCat.of K)) := hD
  obtain ⟨hProperJ,hRelJ,hNef,hOld,hInner⟩ := hSpec J hDimJ
  let _ : IsProper (J.subscheme ↘ Spec (CommRingCat.of K)) := hProperJ
  let _ : RelativeDimensionLE 1 (J.subscheme ↘ Spec (CommRingCat.of K)) := hRelJ
  have hCompare (A : NativeRealPic G) (B : NativeRealPic I.blowup)
      (hAB : nativeRealPicPullback jK A = nativeRealPicPullback eK.hom B) :
      nativeRealCurveDegree K (J.subschemeι ≫ jGeom) (nativeRealPicPullback jA A) =
        nativeRealCurveDegree K f B := by
    calc
      _ = nativeRealCurveDegree K J.subschemeι
          (nativeRealPicPullback jGeom (nativeRealPicPullback jA A)) :=
        (actual_native_real_curve_degree_pullback K J.subschemeι jGeom (nativeRealPicPullback jA A)).symm
      _ = nativeRealCurveDegree K J.subschemeι (nativeRealPicPullback jK A) :=
        congrArg (fun L : NativeRealPic G →ₗ[ℝ] NativeRealPic XK =>
          nativeRealCurveDegree K J.subschemeι (L A))
          (actual_native_real_pic_pullback_comp jGeom jA).symm
      _ = nativeRealCurveDegree K f0 (nativeRealPicPullback jK A) :=
        (hKernel (nativeRealPicPullback jK A)).symm
      _ = nativeRealCurveDegree K f0 (nativeRealPicPullback eK.hom B) :=
        congrArg (nativeRealCurveDegree K f0) hAB
      _ = nativeRealCurveDegree K (f0 ≫ eK.hom) B :=
        actual_native_real_curve_degree_pullback K f0 eK.hom B
      _ = _ := congrArg (fun u : C ⟶ I.blowup => nativeRealCurveDegree K u B) hE
  have hCompD := hCompare Drel DK hClass
  refine ⟨hCompD ▸ hNef,?_,?_⟩
  · intro hOS hN
    by_contra hNot
    have h0 : nativeRealCurveDegree K f DK = 0 :=
      le_antisymm (le_of_not_gt hNot) (hCompD ▸ hNef)
    have h0Form : nativeRealCurveDegree K (J.subschemeι ≫ jGeom) (nativeRealPicPullback jA Drel) = 0 :=
      hCompD.trans h0
    have hBaseZero (A : NativeRealPic Y) :
        nativeRealCurveDegree K f (nativeRealPicPullback (β ≫ q) A) = 0 := by
      have hA : nativeRealPicPullback jK (nativeRealPicPullback fY A) =
          nativeRealPicPullback eK.hom (nativeRealPicPullback (β ≫ q) A) := by
        calc
          _ = nativeRealPicPullback (jK ≫ fY) A :=
            (congrArg (fun L : NativeRealPic Y →ₗ[ℝ] NativeRealPic XK => L A)
              (actual_native_real_pic_pullback_comp jK fY)).symm
          _ = nativeRealPicPullback (eK.hom ≫ β ≫ q) A :=
            congrArg (fun u : XK ⟶ Y => nativeRealPicPullback u A) hBase.symm
          _ = _ := congrArg (fun L : NativeRealPic Y →ₗ[ℝ] NativeRealPic XK => L A)
            (actual_native_real_pic_pullback_comp eK.hom (β ≫ q))
      exact (hCompare (nativeRealPicPullback fY A) (nativeRealPicPullback (β ≫ q) A) hA).symm.trans
        (hOld hOS h0Form A)
    exact hNot (actual_native_marked_strict_old_curve_positivity K hDim q aY hAY m hd hCart f hBaseZero D₀ n hN)
  · intro i hIS h0 a
    let b : Σ j, Marks j := ⟨i,a⟩
    have hA : nativeRealPicPullback jK ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (H b)) =
        nativeRealPicPullback eK.hom ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (mk (hCart b).toInvertibleSheaf)) := by
      simp only [nativeRealPicPullback,LinearMap.baseChange_tmul,
        Scheme.Hom.picardPullbackLinearMap_ofMul,hH b]
    exact (hCompare ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (H b))
      ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (mk (hCart b).toInvertibleSheaf)) hA).symm.trans
      (hInner i hIS (hCompD.trans h0) a)

end
end BiranII.NativeGeometricMarkedNefFromFormalSpecialization
