import BiranIINativeCentralSameSeamCoefficientSquare

/-! Exact range transport for the true selected vertical restriction
through the SAME global seam coefficient map. The local comparison
iso is the actual pullback of that global line iso. This reads real
native Γ and proves equal images; no rank-only or arbitrary target
normalisation is involved. The next scalar-independence step replaces
only the genuine local line iso by the genuine native top-jet one. -/
namespace BiranII.NativeCentralSameSeamVerticalRange
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativePullbackSections
open BiranII.NativeClosedLineDiagram BiranII.NativeCentralCommonSeamReadback
open BiranII.NativeCentralFixedSeamTrace BiranII.NativeFixedAttachingTraceTransport
open BiranII.NativePullbackTraceSectionsIso BiranII.NativeIsoGroundGlobalSections
open BiranII.NativeCentralSameSeamCoefficientSquare BiranII.NativePushforwardGlobalSectionsCokernel
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

set_option maxRecDepth 2048 in
theorem actual_native_central_same_seam_vertical_range
    (k : Type u) [Field k] {X B R P : Scheme.{u}}
    (I J : X.IdealSheafData) (M : X.Modules)
    [X.Over (Spec (CommRingCat.of k))]
    [B.Over (Spec (CommRingCat.of k))] [J.subscheme.Over (Spec (CommRingCat.of k))]
    [R.Over (Spec (CommRingCat.of k))] [(I ⊔ J).subscheme.Over (Spec (CommRingCat.of k))]
    [P.Over (Spec (CommRingCat.of k))]
    [J.subschemeι.IsOver (Spec (CommRingCat.of k))]
    [(I ⊔ J).subschemeι.IsOver (Spec (CommRingCat.of k))]
    (eB : B ≅ J.subscheme) [eB.hom.IsOver (Spec (CommRingCat.of k))]
    (eR : R ≅ (I ⊔ J).subscheme)
    (j : R ⟶ B) [j.IsOver (Spec (CommRingCat.of k))]
    (h : j ≫ eB.hom =
      eR.hom ≫ Scheme.IdealSheafData.inclusion (show J ≤ I ⊔ J from le_sup_right))
    (N : B.Modules) (eN : N ≅ (pullback eB.hom).obj ((pullback J.subschemeι).obj M))
    (w : (I ⊔ J).subscheme ≅ P) [w.hom.IsOver (Spec (CommRingCat.of k))]
    [(eR ≪≫ w).hom.IsOver (Spec (CommRingCat.of k))]
    (T : P.Modules)
    (eC : (pullback (I ⊔ J).subschemeι).obj M ≅ (pullback w.hom).obj T) :
    let _A := (pullback J.subschemeι).obj M
    let C := (pullback (I ⊔ J).subschemeι).obj M
    let j₀ := Scheme.IdealSheafData.inclusion (show J ≤ I ⊔ J from le_sup_right)
    let e₀ := nativeClosedRestrictionAmbientIso (show J ≤ I ⊔ J from le_sup_right) M ≪≫ eC
    let eAlt := nativeFixedAttachingTraceIso eB eR j j₀ h eN w T e₀
    let G := (nativeActualPushforwardGlobalSectionsEquiv k (I ⊔ J).subschemeι C).trans
      (nativePullbackTraceSectionsIso k w T eC)
    let L := (nativeActualPushforwardGlobalSectionsEquiv k j ((pullback j).obj N)).trans
      (nativePullbackTraceSectionsIso k (eR ≪≫ w) T eAlt)
    let f := nativeActualGroundSectionsMap k
      (actualClosedLineRestriction (show J ≤ I ⊔ J from le_sup_right) M)
    let g := nativeActualGroundSectionsMap k (nativePushPullLineUnit j N)
    (LinearMap.range f).map G.toLinearMap = (LinearMap.range g).map L.toLinearMap := by
  intro A C j₀ e₀ eAlt G L f g
  let E₀ := (nativeActualIsoPullbackGroundSections k eB A).trans
    (nativeActualModuleIsoGroundSections k eN.symm)
  let G₀ := nativePullbackTraceSectionsIso k w T eC
  let L₀ := nativePullbackTraceSectionsIso k (eR ≪≫ w) T eAlt
  let E := (nativeActualPushforwardGlobalSectionsEquiv k J.subschemeι A).trans E₀
  have hSq (s : Γ(nativePushPullLine J.subschemeι M,⊤)) :
      G (f s) = L (g (E s)) := by
    calc
      _ = G₀ ((actualClosedLineRestriction (show J ≤ I ⊔ J from le_sup_right) M).app ⊤ s) := rfl
      _ = L₀ (actualNativePullSection j N ⊤ (E₀ s)) :=
        actual_native_central_same_seam_vertical_coefficient_square k I J M eB eR j h N eN w T eC s
      _ = _ := rfl
  ext y
  constructor
  · intro hy
    obtain ⟨z,hz,hy⟩ := Submodule.mem_map.mp hy
    obtain ⟨s,hs⟩ := LinearMap.mem_range.mp hz
    refine Submodule.mem_map.mpr ⟨g (E s),LinearMap.mem_range.mpr ⟨E s,rfl⟩,?_⟩
    exact (hSq s).symm.trans ((congrArg G hs).trans hy)
  · intro hy
    obtain ⟨z,hz,hy⟩ := Submodule.mem_map.mp hy
    obtain ⟨x,hx⟩ := LinearMap.mem_range.mp hz
    obtain ⟨s,hs⟩ := E.surjective x
    refine Submodule.mem_map.mpr ⟨f s,LinearMap.mem_range.mpr ⟨s,rfl⟩,?_⟩
    exact (hSq s).trans ((congrArg (fun t => L (g t)) hs).trans ((congrArg L hx).trans hy))

end
end BiranII.NativeCentralSameSeamVerticalRange
