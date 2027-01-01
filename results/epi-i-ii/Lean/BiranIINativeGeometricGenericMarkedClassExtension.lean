import BiranIINativeGluedMarkedGenericBlowup
import BiranIINativeRealPicardCurveReadback

/-! Geometric generic scalar extension of an already identified actual
marked model. Start from the same genuine formal generic F0, its
actual isomorphism to the literal marked blowup, and its proved
primitive class readbacks. Construct the native K-blowup on the
same base-changed labels. Preserve both projections, every marked
ideal/class and the full originally signed real relative Drel. -/
namespace BiranII.NativeGeometricGenericMarkedClassExtension
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeGluedMarkedGenericBlowup BiranII.NativeRealPicardCurveReadback
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u w w'
theorem actual_native_geometric_generic_marked_class_extension
    (F K : Type u) [Field F] [Field K] [Algebra F K]
    {T Xη Y G : Scheme.{u}} (rT : T ⟶ Spec (CommRingCat.of F))
    (rη : Xη ⟶ Spec (CommRingCat.of F))
    (q : T ⟶ Y) (jη : Xη ⟶ G) (fY : G ⟶ Y)
    {ν : Type w} [Finite ν] {μ : Type w'} [Finite μ]
    (m : ν → SplitEpi rT) [∀ a, IsClosedImmersion (m a).section_]
    (hd : Pairwise fun a b => Disjoint ((m a).section_.ker.support : Set ↥T)
      ((m b).section_.ker.support : Set ↥T)) :
    let I : T.IdealSheafData := ⨅ a, (m a).section_.ker
    ∀ (eη : Xη ≅ I.blowup)
      (hCart : ∀ a, ((m a).section_.ker.comap I.blowupToBase).IsEffectiveCartier),
      eη.hom ≫ I.blowupToBase ≫ rT = rη →
      eη.hom ≫ I.blowupToBase ≫ q = jη ≫ fY →
      ∀ (H : ν → LineBundleClass G) (V : μ → LineBundleClass G),
      (∀ a, LineBundleClass.pullback jη (H a) =
        LineBundleClass.pullback eη.hom (mk (hCart a).toInvertibleSheaf)) →
      (∀ i, LineBundleClass.pullback jη (V i) = 1) →
      let aK := Spec.map (CommRingCat.ofHom (algebraMap F K))
      let XK := pullback rη aK
      let jK := pullback.fst rη aK ≫ jη
      let rK := pullback.snd rη aK
      let TK := pullback rT aK
      let fK := pullback.fst rT aK
      let pTK := pullback.snd rT aK
      let mK : ν → (Spec (CommRingCat.of K) ⟶ TK) := fun a => ((m a).pullback aK).section_
      let IK : TK.IdealSheafData := ⨅ a, (mK a).ker
      ∃ (eK : XK ≅ IK.blowup)
        (hCartK : ∀ a, ((mK a).ker.comap IK.blowupToBase).IsEffectiveCartier),
        eK.hom ≫ IK.blowupToBase ≫ pTK = rK ∧
        eK.hom ≫ IK.blowupToBase ≫ fK ≫ q = jK ≫ fY ∧
        (∀ a, mK a ≫ pTK = 𝟙 _ ∧ mK a ≫ fK = aK ≫ (m a).section_ ∧
          (mK a).ker = (m a).section_.ker.comap fK ∧
          LineBundleClass.pullback jK (H a) =
            LineBundleClass.pullback eK.hom (mk (hCartK a).toInvertibleSheaf)) ∧
        IK = I.comap fK ∧
        (∀ i, LineBundleClass.pullback jK (V i) = 1) ∧
        let _ : Fintype ν := Fintype.ofFinite ν
        let _ : Fintype μ := Fintype.ofFinite μ
        ∀ (D₀ : NativeRealPic Y) (nV : μ → ℝ) (nH : ν → ℝ),
          let Drel : NativeRealPic G := nativeRealPicPullback fY D₀ +
            (∑ a, nH a ⊗ₜ[ℤ] Additive.ofMul (H a)) +
            ∑ i, nV i ⊗ₜ[ℤ] Additive.ofMul (V i)
          let DK : NativeRealPic IK.blowup :=
            nativeRealPicPullback (IK.blowupToBase ≫ fK ≫ q) D₀ +
              ∑ a, nH a ⊗ₜ[ℤ] Additive.ofMul (mk (hCartK a).toInvertibleSheaf)
          nativeRealPicPullback jK Drel = nativeRealPicPullback eK.hom DK := by
  classical
  intro I eη hCart hG hB H V hH hV aK XK jK rK TK fK pTK mK IK
  let bG : Xη ⟶ T := eη.hom ≫ I.blowupToBase
  have hb : bG ≫ rT = rη := (Category.assoc _ _ _).trans hG
  let _ : Flat aK := Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat F K))
  have hPB : IsPullback (pullback.fst rη aK) rK (bG ≫ rT) aK := by
    rw [hb]
    exact IsPullback.of_hasPullback rη aK
  have hEq (a : ν) : (m a).section_.ker.comap bG =
      ((m a).section_.ker.comap I.blowupToBase).comap eη.hom := comap_comp _ _ _
  let _ : Flat eη.hom := inferInstance
  have hCartM (a : ν) : ((m a).section_.ker.comap bG).IsEffectiveCartier :=
    Eq.mpr (congrArg (fun J : Xη.IdealSheafData => J.IsEffectiveCartier) (hEq a))
      ((hCart a).comap eη.hom)
  have hPicM (a : ν) : LineBundleClass.pullback eη.hom (mk (hCart a).toInvertibleSheaf) =
      mk (hCartM a).toInvertibleSheaf :=
    ((hCart a).pullback_mk_toInvertibleSheaf ((hCart a).comap eη.hom)).trans
      (mk_toInvertibleSheaf_congr _ _ (hEq a).symm)
  obtain ⟨eK,hCartK,hKF,hKR,hMarks,hK,hI,_hIdeal,hPic⟩ :=
    actual_native_glued_marked_generic_blowup rT bG aK m hd I rfl eη rfl
      (pullback.fst rη aK) rK hPB hCartM
  have hBase : eK.hom ≫ IK.blowupToBase ≫ fK ≫ q = jK ≫ fY := by
    calc
      _ = (eK.hom ≫ IK.blowupToBase ≫ fK) ≫ q := by simp only [Category.assoc]
      _ = (pullback.fst rη aK ≫ bG) ≫ q :=
        congrArg (fun u : XK ⟶ T => u ≫ q) hKF
      _ = pullback.fst rη aK ≫ (bG ≫ q) := Category.assoc _ _ _
      _ = pullback.fst rη aK ≫ (jη ≫ fY) :=
        congrArg (fun u => pullback.fst rη aK ≫ u) ((Category.assoc _ _ _).trans hB)
      _ = _ := (Category.assoc _ _ _).symm
  have hHorizontal (a : ν) : LineBundleClass.pullback jK (H a) =
      LineBundleClass.pullback eK.hom (mk (hCartK a).toInvertibleSheaf) := by
    calc
      _ = LineBundleClass.pullback (pullback.fst rη aK) (LineBundleClass.pullback jη (H a)) :=
        (LineBundleClass.pullback_comp _ _ _).symm
      _ = LineBundleClass.pullback (pullback.fst rη aK)
          (LineBundleClass.pullback eη.hom (mk (hCart a).toInvertibleSheaf)) :=
        congrArg (LineBundleClass.pullback (pullback.fst rη aK)) (hH a)
      _ = LineBundleClass.pullback (pullback.fst rη aK) (mk (hCartM a).toInvertibleSheaf) :=
        congrArg (LineBundleClass.pullback (pullback.fst rη aK)) (hPicM a)
      _ = _ := hPic a
  have hVertical (i : μ) : LineBundleClass.pullback jK (V i) = 1 := by
    change LineBundleClass.pullback (pullback.fst rη aK ≫ jη) (V i) = 1
    rw [← LineBundleClass.pullback_comp,hV i,LineBundleClass.pullback_one]
  refine ⟨eK,hCartK,hKR,hBase,?_,hI,hVertical,?_⟩
  · intro a
    exact ⟨((m a).pullback aK).id,(hMarks a).w,hK a,hHorizontal a⟩
  intro ftν ftμ D₀ nV nH Drel DK
  let _ : Fintype ν := ftν
  let _ : Fintype μ := ftμ
  have h := (actual_native_real_outer_class_restriction jK eK fY
    (IK.blowupToBase ≫ fK ≫ q) H (fun a => mk (hCartK a).toInvertibleSheaf) V
    hBase hHorizontal hVertical D₀ nH nV).1
  change nativeRealPicPullback jK (nativeRealPicPullback fY D₀ +
    (∑ a, nH a ⊗ₜ[ℤ] Additive.ofMul (H a)) +
    ∑ i, nV i ⊗ₜ[ℤ] Additive.ofMul (V i)) = _
  rw [add_right_comm]
  exact h

end
end BiranII.NativeGeometricGenericMarkedClassExtension
