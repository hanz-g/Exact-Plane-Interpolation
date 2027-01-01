import BiranIINativeOrdinaryInnerGluedComparison

/-! Compare the actual ordinary and central restrictions in the fixed
global layer map already used for the old component. The established
native square determines the same image for this exact eFixed, rather
than a separately chosen coefficient equivalence. -/
namespace BiranII.NativeOrdinaryInnerFixedLayerComparison
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII BiranII.NativeClosedLineDiagram BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeSelectedClosedLineLinearEqualizer BiranII.NativeTopJetTraceMotion
open BiranII.NativeOrdinaryInnerGluedComparison BiranII.OriginalOrdinaryPlaneAttachingDefects
open BiranII.OriginalSecondSelectedCentralVerticalRestriction
open BiranII.NativeAttachingTopLayerComparison BiranII.NativeSelectedComponentGammaHOneDefect
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u w

def OrdinaryInnerFixedLayerComparison
    (k : Type u) [Field k] {X O : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    (I J : X.IdealSheafData) (M : X.Modules)
    (rO : O ⟶ Spec (CommRingCat.of k)) (Dord : O.IdealSheafData) (Lord Lminus : O.Modules)
    {ν : Type w} (s : Finset ν) (p : ν → k × k) (n : ν → ℕ) (d : ℕ)
    (eFixed : Γ(nativePushPullLine (I ⊔ J).subschemeι M,⊤) ≃ₗ[k] Layer k d) : Prop :=
  let _ : O.Over (Spec (CommRingCat.of k)) := ⟨rO⟩
  let _ : J.subscheme.Over (Spec (CommRingCat.of k)) := ⟨J.subschemeι ≫ (X ↘ Spec (CommRingCat.of k))⟩
  let res := nativeActualGroundSectionsMap k (nativePushPullLineUnit Dord.subschemeι Lord)
  let g := nativeActualGroundSectionsMap k (actualClosedLineRestriction (show J ≤ I ⊔ J from le_sup_right) M)
  ∃ (eSource : Γ(Lord,⊤) ≃ₗ[k] Γ(nativePushPullLine J.subschemeι M,⊤))
      (eTarget : Γ(nativePushPullLine Dord.subschemeι Lord,⊤) ≃ₗ[k]
        Γ(nativePushPullLine (I ⊔ J).subschemeι M,⊤)),
    (∀ a, eTarget (res a) = g (eSource a)) ∧
    (LinearMap.range res).map (eTarget.trans eFixed).toLinearMap =
      (LinearMap.range g).map eFixed.toLinearMap ∧
    (LinearMap.range g).map eFixed.toLinearMap =
      LinearMap.range (topJetTrace (fun a : s => n a.val) (fun a : s => p a.val) d) ∧
    Nonempty (Γ(Lminus,⊤) ≃ₗ[k] LinearMap.ker g) ∧
    Nonempty (Cohomology Lord 1 ≃ₗ[k] Cohomology ((Scheme.Modules.pullback J.subschemeι).obj M) 1)

theorem actual_native_ordinary_glued_comparison_with_fixed_layer
    (k : Type u) [Field k] {X O : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    (I J : X.IdealSheafData) (M : X.Modules)
    (rO : O ⟶ Spec (CommRingCat.of k)) (Dord : O.IdealSheafData) (Lord Lminus : O.Modules)
    {ν : Type w} (s : Finset ν) (p : ν → k × k) (n : ν → ℕ) (d : ℕ)
    (eFixed : Γ(nativePushPullLine (I ⊔ J).subschemeι M,⊤) ≃ₗ[k] Layer k d)
    (hW : (LinearMap.range (nativeActualGroundSectionsMap k
        (actualClosedLineRestriction (show J ≤ I ⊔ J from le_sup_right) M))).map eFixed.toLinearMap =
      LinearMap.range (topJetTrace (fun a : s => n a.val) (fun a : s => p a.val) d))
    (hC : OrdinaryInnerGluedComparison k (X ↘ Spec (CommRingCat.of k)) I J M rO Dord Lord Lminus s p n d) :
    OrdinaryInnerFixedLayerComparison k I J M rO Dord Lord Lminus s p n d eFixed := by
  classical
  unfold OrdinaryInnerFixedLayerComparison
  intro overO overJ res g
  let _ : O.Over (Spec (CommRingCat.of k)) := overO
  let _ : J.subscheme.Over (Spec (CommRingCat.of k)) := overJ
  obtain ⟨eSource,eTarget,_eT,hComm,_hMap,_hTrace,hBeta,hHOne⟩ := hC
  refine ⟨eSource,eTarget,hComm,?_,hW,hBeta,hHOne⟩
  ext z
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨g (eSource x),⟨eSource x,rfl⟩,congrArg eFixed (hComm x).symm⟩
  · rintro ⟨_,⟨y,rfl⟩,rfl⟩
    obtain ⟨x,rfl⟩ := eSource.surjective y
    exact ⟨res x,⟨x,rfl⟩,congrArg eFixed (hComm x)⟩

theorem actual_native_ordinary_inner_fixed_layer_comparison
    (k : Type u) [Field k] [Infinite k] {X B E O Eord : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))]
    (I J : X.IdealSheafData) (M : X.Modules)
    (rB : B ⟶ Spec (CommRingCat.of k)) (b : B ⟶ E)
    (w : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k))
    (D : B.IdealSheafData) (L : B.Modules)
    (rO : O ⟶ Spec (CommRingCat.of k)) (bOrd : O ⟶ Eord)
    (wOrd : Eord ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k))
    (Dord : O.IdealSheafData) (Lord Lminus : O.Modules)
    {ν : Type w} (s : Finset ν) (p : ν → k × k) (n : ν → ℕ) (d : ℕ)
    (eFixed : Γ(nativePushPullLine (I ⊔ J).subschemeι M,⊤) ≃ₗ[k] Layer k d)
    (hW : (LinearMap.range (nativeActualGroundSectionsMap k
        (actualClosedLineRestriction (show J ≤ I ⊔ J from le_sup_right) M))).map eFixed.toLinearMap =
      LinearMap.range (topJetTrace (fun a : s => n a.val) (fun a : s => p a.val) d))
    (hSquare : ActualCentralVerticalRestrictionSquare k (X ↘ Spec (CommRingCat.of k)) rB I J D M L)
    (hTop : NativeCanonicalAttachingTopLayerComparison k rB b w D L s p n d)
    (hGamma : SelectedComponentGammaHOneResult k (J.subschemeι ≫ (X ↘ Spec (CommRingCat.of k)))
      ((Scheme.Modules.pullback J.subschemeι).obj M) s p n d)
    (hOrd : OrdinaryCanonicalAttachingDefects k rO bOrd wOrd Dord Lord Lminus
      (Finset.univ : Finset s) (fun a : s => p a.val) (fun a : s => n a.val) d) :
    OrdinaryInnerFixedLayerComparison k I J M rO Dord Lord Lminus s p n d eFixed :=
  actual_native_ordinary_glued_comparison_with_fixed_layer k I J M rO Dord Lord Lminus s p n d eFixed hW
    (actual_native_ordinary_inner_glued_comparison k (X ↘ Spec (CommRingCat.of k)) I J M
      rB b w D L rO bOrd wOrd Dord Lord Lminus s p n d hSquare hTop hGamma hOrd)

end
end BiranII.NativeOrdinaryInnerFixedLayerComparison
