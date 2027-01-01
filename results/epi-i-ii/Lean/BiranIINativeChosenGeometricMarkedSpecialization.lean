import BiranIINativeGeometricMarkedNefFromFormalSpecialization
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! Fix the actual geometric existential witness before applying
the original curvewise specialization. This genuine choice bridge
retains BOTH maps, each horizontal exceptional line, every vertical
line and the all-weights signed real readback. Proper/noetherian and
affine follow from the same Cartesian original surface, and an ample
line from original projectivity, without additional geometry. -/
namespace BiranII.NativeChosenGeometricMarkedSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeRealPicardCurveReadback
open BiranII.NativeGeometricMarkedNefFromFormalSpecialization
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u w w'

theorem actual_native_chosen_geometric_marked_specialization
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {XK X G T Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k)) [IsProper π]
    (hY : let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩; Y.IsProjectiveOver k)
    (rK : XK ⟶ Spec (CommRingCat.of K))
    (rT : T ⟶ Spec (CommRingCat.of K))
    (jGeom : XK ⟶ X) (jA : X ⟶ G) (fY : G ⟶ Y)
    (q : T ⟶ Y) (jK : XK ⟶ G) (hJ : jGeom ≫ jA = jK)
    (hPB : IsPullback q rT π (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    {ι : Type w} {Marks : ι → Type w'} [Finite ι] [Finite (Σ i, Marks i)]
    (m : (Σ i, Marks i) → (Spec (CommRingCat.of K) ⟶ T))
    (hd : Pairwise fun a b => Disjoint ((m a).ker.support : Set ↥T) ((m b).ker.support : Set ↥T))
    (H : (Σ i, Marks i) → LineBundleClass G) (Vert : ι → LineBundleClass G) :
    let I : T.IdealSheafData := ⨅ a, (m a).ker
    let β := I.blowupToBase
    ∀ (hGeo : ∃ (eK : XK ≅ I.blowup)
      (hCart : ∀ a, ((m a).ker.comap β).IsEffectiveCartier),
      eK.hom ≫ β ≫ rT = rK ∧
      eK.hom ≫ β ≫ q = jK ≫ fY ∧
      (∀ a, LineBundleClass.pullback jK (H a) =
        LineBundleClass.pullback eK.hom (mk (hCart a).toInvertibleSheaf)) ∧
      (∀ i, LineBundleClass.pullback jK (Vert i) = 1) ∧
      let _ : Fintype ι := Fintype.ofFinite ι
      let _ : Fintype (Σ i, Marks i) := Fintype.ofFinite (Σ i, Marks i)
      ∀ (D₀ : NativeRealPic Y) (nV : ι → ℝ) (n : (Σ i, Marks i) → ℝ),
        let Drel : NativeRealPic G := nativeRealPicPullback fY D₀ +
          (∑ a, n a ⊗ₜ[ℤ] Additive.ofMul (H a)) +
          ∑ i, nV i ⊗ₜ[ℤ] Additive.ofMul (Vert i)
        let DK : NativeRealPic I.blowup := nativeRealPicPullback (β ≫ q) D₀ +
          ∑ a, n a ⊗ₜ[ℤ] Additive.ofMul (mk (hCart a).toInvertibleSheaf)
        nativeRealPicPullback jK Drel = nativeRealPicPullback eK.hom DK),
      let _eK : XK ≅ I.blowup := Classical.choose hGeo
      let hGeoRest := Classical.choose_spec hGeo
      let hCart : ∀ a, ((m a).ker.comap β).IsEffectiveCartier := Classical.choose hGeoRest
      let _hRead := Classical.choose_spec hGeoRest
      let _ : Fintype ι := Fintype.ofFinite ι
      let _ : Fintype (Σ i, Marks i) := Fintype.ofFinite (Σ i, Marks i)
      ∀ (D₀ : NativeRealPic Y) (nV : ι → ℝ) (n : (Σ i, Marks i) → ℝ),
        let Drel : NativeRealPic G := nativeRealPicPullback fY D₀ +
          (∑ a, n a ⊗ₜ[ℤ] Additive.ofMul (H a)) +
          ∑ i, nV i ⊗ₜ[ℤ] Additive.ofMul (Vert i)
        let DK : NativeRealPic I.blowup := nativeRealPicPullback (β ≫ q) D₀ +
          ∑ a, n a ⊗ₜ[ℤ] Additive.ofMul (mk (hCart a).toInvertibleSheaf)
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
  intro I β hGeo eK hGeoRest hCart hRead ftI ftS D₀ nV n Drel DK OldStrict InnerStrict hSpec
  let _ : Fintype ι := ftI
  let _ : Fintype (Σ i, Marks i) := ftS
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  let _ : Y.IsProjectiveOver k := hY
  obtain ⟨aY,hAY⟩ := Scheme.IsProjectiveOver.exists_isAmple k Y
  let _ : IsProper rT := MorphismProperty.of_isPullback (P := @IsProper) hPB inferInstance
  let _ : IsNoetherian T := isNoetherian_of_finiteType rT
  let _ : IsAffineHom q :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) hPB.flip (isAffineHom_of_isAffine _)
  have hBase : eK.hom ≫ β ≫ q = (jGeom ≫ jA) ≫ fY :=
    hRead.2.1.trans (congrArg (fun u => u ≫ fY) hJ.symm)
  have hH (a : Σ i, Marks i) : LineBundleClass.pullback (jGeom ≫ jA) (H a) =
      LineBundleClass.pullback eK.hom (mk (hCart a).toInvertibleSheaf) :=
    (congrArg (fun u : XK ⟶ G => LineBundleClass.pullback u (H a)) hJ).trans (hRead.2.2.1 a)
  have hClass : nativeRealPicPullback (jGeom ≫ jA) Drel = nativeRealPicPullback eK.hom DK :=
    (congrArg (fun u : XK ⟶ G => nativeRealPicPullback u Drel) hJ).trans
      (hRead.2.2.2.2 D₀ nV n)
  intro C p _ _ _ f _ hf hDim
  exact actual_native_geometric_marked_nef_from_formal_specialization K rK rT jGeom jA fY q
    (mk aY) hAY m hd eK hCart hRead.1 hBase H Drel D₀ n hClass hH OldStrict InnerStrict hSpec
    (C := C) p f hf hDim

end
end BiranII.NativeChosenGeometricMarkedSpecialization
