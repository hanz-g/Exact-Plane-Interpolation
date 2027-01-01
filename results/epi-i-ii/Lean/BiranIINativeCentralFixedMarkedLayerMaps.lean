import BiranIINativeCentralFixedSeamGeometry
import BiranIINativeCentralFixedOuterLayerMap
import BiranIINativeCentralSameSeamTopLayerRange

/-! One actual marked seam of the original fixed outer corner. The
old strict surface and old labelled seam line are fixed. The genuine
selected global/local scheme arrows and the true marked local
top-layer comparison determine a SINGLE linear coordinate map eT.
Both actual central maps have the required fixed-outer and moved
jet images through this SAME eT. -/
namespace BiranII.NativeCentralFixedMarkedLayerMaps
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open BiranII BiranII.NativeClosedLineDiagram BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeCentralMultiSeam BiranII.NativeIsoGroundGlobalSections
open BiranII.NativeSelectedClosedLineLinearEqualizer
open BiranII.NativeCentralFixedSeamGeometry BiranII.NativeCentralFixedSeamTrace
open BiranII.NativeCentralFixedOuterLayerMap BiranII.NativeCentralSameSeamTopLayerRange
open BiranII.NativePullbackTraceSectionsIso BiranII.NativeAttachingTraceTopLayerRange
open BiranII.NativeAttachingBinaryProjectiveFractions BiranII.ProjectiveLabelledHyperplaneMap
open BiranII.NativeAttachingTopLayerComparison BiranII.NativeTopJetTraceMotion
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u v z
variable (k : Type u) [Field k] [Infinite k]
local notation "GP" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)
local notation "GL" => (attachingGrading k)
local notation "jL" => (projectiveLabelledHyperplane (k := k) (none : Option (Fin 2)))

set_option maxRecDepth 2048 in
theorem actual_native_central_fixed_marked_layer_maps
    {X X₀ B E E₀ : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    [B.Over (Spec (CommRingCat.of k))]
    {ι : Type v} (I : X.IdealSheafData) (J : ι → X.IdealSheafData) (M : X.Modules)
    (I₀ : X₀.IdealSheafData) [I₀.subscheme.Over (Spec (CommRingCat.of k))]
    [I.subscheme.Over (Spec (CommRingCat.of k))] [I.subschemeι.IsOver (Spec (CommRingCat.of k))]
    (a : X ⟶ X₀) (eX : I.subscheme ≅ I₀.subscheme) [eX.hom.IsOver (Spec (CommRingCat.of k))]
    (hX : eX.hom ≫ I₀.subschemeι = I.subschemeι ≫ a)
    (M₀ : I₀.subscheme.Modules) (eM : (pullback I.subschemeι).obj M ≅ (pullback eX.hom).obj M₀)
    (i : ι) [(J i).subscheme.Over (Spec (CommRingCat.of k))]
    [(I ⊔ J i).subscheme.Over (Spec (CommRingCat.of k))]
    [(J i).subschemeι.IsOver (Spec (CommRingCat.of k))]
    [(I ⊔ J i).subschemeι.IsOver (Spec (CommRingCat.of k))]
    (D : B.IdealSheafData) (D₀ : E₀.IdealSheafData) [D₀.subscheme.Over (Spec (CommRingCat.of k))]
    (b : B ⟶ E) (l : E ⟶ E₀) (emb : E₀ ⟶ X₀)
    (eB : B ≅ (J i).subscheme) [eB.hom.IsOver (Spec (CommRingCat.of k))]
    (eR : D.subscheme ≅ (I ⊔ J i).subscheme)
    (hB : eB.hom ≫ (J i).subschemeι ≫ a = (b ≫ l) ≫ emb)
    (hTri : D.subschemeι ≫ eB.hom = eR.hom ≫
      Scheme.IdealSheafData.inclusion (show J i ≤ I ⊔ J i from le_sup_right))
    (N : B.Modules) (eN : N ≅ (pullback eB.hom).obj ((pullback (J i).subschemeι).obj M))
    (r₀ : D₀.subscheme ⟶ I₀.subscheme) [r₀.IsOver (Spec (CommRingCat.of k))]
    (hOld : D₀.subschemeι ≫ emb = r₀ ≫ I₀.subschemeι)
    (w₀ : E₀ ⟶ Proj GP) [Mono w₀] (wOld : D₀.subscheme ≅ Proj GL)
    (hOldCan : wOld.hom ≫ jL = D₀.subschemeι ≫ w₀)
    (hW : wOld.hom ≫ Proj.toSpecCoeff (R := k) GL = (D₀.subscheme ↘ Spec (CommRingCat.of k)))
    {μ : Type z} (s : Finset μ) (p : μ → k × k) (n : μ → ℕ) (d : ℕ)
    (e₀ : (pullback r₀).obj M₀ ≅ (pullback wOld.hom).obj (Proj.twistingSheaf GL (d : ℤ)))
    (hTop : NativeCanonicalAttachingTopLayerComparison k (B ↘ Spec (CommRingCat.of k))
      b (l ≫ w₀) D N s p n d) :
    let E := (nativeActualIsoPullbackGroundSections k eX M₀).trans (nativeActualModuleIsoGroundSections k eM.symm)
    let eV := E.trans (nativeActualPushforwardGlobalSectionsEquiv k I.subschemeι
      ((pullback I.subschemeι).obj M)).symm
    ∃ eT : nativeClosedGlobalLine (I ⊔ J i) M ≃ₗ[k] Layer k d,
      (∀ x : Γ(M₀,⊤),
        eT (nativeCentralStrictMap k I J M i (eV x)) =
          nativeFixedOldAttachingLayerMap k r₀ M₀ d wOld hW e₀ x) ∧
      (LinearMap.range (nativeCentralVerticalMap k I J M i)).map eT.toLinearMap =
        LinearMap.range (topJetTrace (fun a : s => n a.val) (fun a : s => p a.val) d) := by
  intro Eiso eV
  let rB : B ⟶ Spec (CommRingCat.of k) := B ↘ Spec (CommRingCat.of k)
  let rX : X ⟶ Spec (CommRingCat.of k) := X ↘ Spec (CommRingCat.of k)
  have hTop' := hTop
  unfold NativeCanonicalAttachingTopLayerComparison at hTop'
  obtain ⟨wLoc,hLocGround,_eTrace,_eCoeffs,hLocRead,_hValues⟩ := hTop'
  have hLoc : wLoc.hom ≫ jL = ((D.subschemeι ≫ b) ≫ l) ≫ w₀ :=
    hLocRead.trans (Category.assoc _ _ _).symm
  have hBGround : eB.hom ≫ (J i).subschemeι ≫ rX = rB := by
    have hJ := CategoryTheory.comp_over (f := (J i).subschemeι) (S := Spec (CommRingCat.of k))
    have hB' := CategoryTheory.comp_over (f := eB.hom) (S := Spec (CommRingCat.of k))
    exact (congrArg (eB.hom ≫ ·) hJ).trans hB'
  obtain ⟨e,hFix,hCanon,hRGround⟩ := actual_native_central_fixed_seam_geometry k
    I (J i) I₀ a eX hX D D₀ b l emb eB eR hB hTri r₀ hOld w₀ wLoc wOld
    hLoc hOldCan rB rX hBGround hLocGround
  let wG : (I ⊔ J i).subscheme ≅ Proj GL := e ≪≫ wOld
  let _ : (Proj GL).Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) GL⟩
  let _ : wOld.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hW⟩
  have hWG : wG.hom ≫ Proj.toSpecCoeff (R := k) GL =
      ((I ⊔ J i).subscheme ↘ Spec (CommRingCat.of k)) :=
    hRGround.trans (CategoryTheory.comp_over (f := (I ⊔ J i).subschemeι) (S := Spec (CommRingCat.of k)))
  let _ : wG.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hWG⟩
  have hRead : (eR ≪≫ wG).hom ≫ jL = (D.subschemeι ≫ b) ≫ (l ≫ w₀) :=
    (congrArg (· ≫ jL) hCanon).trans hLocRead
  have hR : (eR ≪≫ wG).hom ≫ Proj.toSpecCoeff (R := k) GL = D.subschemeι ≫ rB :=
    (congrArg (· ≫ Proj.toSpecCoeff (R := k) GL) hCanon).trans hLocGround
  let T := Proj.twistingSheaf GL (d : ℤ)
  let C := nativeCentralFixedOuterSeamIso I (J i) M eX e r₀ hFix M₀ eM wOld T e₀
  let U := nativeActualPushforwardGlobalSectionsEquiv k (I ⊔ J i).subschemeι
    ((pullback (I ⊔ J i).subschemeι).obj M)
  let G := nativePullbackTraceSectionsIso k wG T C
  let eT := (U.trans G).trans (nativeAttachingTraceBinaryLayerIso k d)
  have hOuter : ∀ x : Γ(M₀,⊤),
      eT (nativeCentralStrictMap k I J M i (eV x)) =
        nativeFixedOldAttachingLayerMap k r₀ M₀ d wOld hW e₀ x :=
    actual_native_central_fixed_outer_layer_map k I J M i eX e r₀ hFix M₀ eM d wOld hW hWG e₀
  have hRange : (LinearMap.range (nativeCentralVerticalMap k I J M i)).map eT.toLinearMap =
      LinearMap.range (topJetTrace (fun a : s => n a.val) (fun a : s => p a.val) d) :=
    actual_native_central_same_seam_top_layer_range k I J M i D eB eR hTri N eN b (l ≫ w₀) wG hWG
      hR hRead s p n d C hTop
  exact ⟨eT,hOuter,hRange⟩

end
end BiranII.NativeCentralFixedMarkedLayerMaps
