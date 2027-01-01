import BiranIIOriginalOrdinaryPlaneAttachingDefects
import BiranIINativeCentralVerticalJetNumbers
import BiranIIOriginalSecondSelectedCentralVerticalGammaHOneDefect
import BiranIINativeAttachingTraceImage
import BiranIINativeLinearKernelCokernelSquare

/-! The ordinary inner restriction and the actual selected central vertical
restriction are identified as linear maps, on the exact same marked
top-jet coefficients. The only reindexing is the canonical equivalence
between a finite label type and the subtype of its entire univ roster. -/
namespace BiranII.NativeOrdinaryInnerGluedComparison
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII BiranII.NativeClosedLineDiagram BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.OriginalOrdinaryPlaneAttachingDefects BiranII.OriginalOrdinaryPlaneAttachingMarkedRestriction
open BiranII.NativeCentralMultiSeam BiranII.NativeSelectedClosedLineLinearEqualizer
open BiranII.OriginalSecondSelectedCentralVerticalRestriction
open BiranII.NativeSelectedComponentGammaHOneDefect
open BiranII.NativeAttachingTraceImage BiranII.NativeAttachingTopLayerComparison
open BiranII.NativeRetainedBinaryFormEquiv BiranII.NativeTopJetTraceMotion
open BiranII.NativeLinearKernelCokernelSquare
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u w

def univJetTargetEquiv (k : Type u) [Field k] {ν : Type w} [Fintype ν]
    (n : ν → ℕ) :
    Targets k (fun a : (Finset.univ : Finset ν) => n a.val) ≃ₗ[k] Targets k n where
  toFun x a := x ⟨a,Finset.mem_univ a⟩
  invFun x a := x a.val
  left_inv x := by funext a; rfl
  right_inv x := by funext a; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def univJetKernelEquiv (k : Type u) [Field k] {ν : Type w} [Fintype ν]
    (n : ν → ℕ) (p : ν → k × k) (d : ℕ) :
    LinearMap.ker (atSites (fun a : (Finset.univ : Finset ν) => n a.val)
      (fun a : (Finset.univ : Finset ν) => p a.val) d) ≃ₗ[k] LinearMap.ker (atSites n p d) :=
  nativeLinearKernelEquivOfSquare _ _ (LinearEquiv.refl k _) (univJetTargetEquiv k n)
    (by intro x; funext a; rfl)

theorem actual_univ_jet_kernel_value (k : Type u) [Field k] {ν : Type w} [Fintype ν]
    (n : ν → ℕ) (p : ν → k × k) (d : ℕ)
    (x : LinearMap.ker (atSites (fun a : (Finset.univ : Finset ν) => n a.val)
      (fun a : (Finset.univ : Finset ν) => p a.val) d)) :
    (univJetKernelEquiv k n p d x).val = x.val := rfl

def univJetCokernelEquiv (k : Type u) [Field k] {ν : Type w} [Fintype ν]
    (n : ν → ℕ) (p : ν → k × k) (d : ℕ) :
    (Targets k (fun a : (Finset.univ : Finset ν) => n a.val) ⧸
      LinearMap.range (atSites (fun a : (Finset.univ : Finset ν) => n a.val)
        (fun a : (Finset.univ : Finset ν) => p a.val) d)) ≃ₗ[k]
      (Targets k n ⧸ LinearMap.range (atSites n p d)) := by
  let f := atSites (fun a : (Finset.univ : Finset ν) => n a.val)
    (fun a : (Finset.univ : Finset ν) => p a.val) d
  let g := atSites n p d
  let e := univJetTargetEquiv k n
  have hSq (x : Lower k d) : e (f x) = g x := by funext a; rfl
  have hRange : (LinearMap.range f).map e.toLinearMap = LinearMap.range g := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x,(hSq x).symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨f x,⟨x,rfl⟩,hSq x⟩
  exact Submodule.Quotient.equiv (LinearMap.range f) (LinearMap.range g) e hRange

def OrdinaryInnerGluedComparison
    (k : Type u) [Field k] {X O : Scheme.{u}} (rX : X ⟶ Spec (CommRingCat.of k))
    (I J : X.IdealSheafData) (M : X.Modules)
    (rO : O ⟶ Spec (CommRingCat.of k)) (Dord : O.IdealSheafData) (Lord Lminus : O.Modules)
    {ν : Type w} (s : Finset ν) (p : ν → k × k) (n : ν → ℕ) (d : ℕ) : Prop :=
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
  let _ : O.Over (Spec (CommRingCat.of k)) := ⟨rO⟩
  let _ : J.subscheme.Over (Spec (CommRingCat.of k)) := ⟨J.subschemeι ≫ rX⟩
  let g := nativeActualGroundSectionsMap k (actualClosedLineRestriction (show J ≤ I ⊔ J from le_sup_right) M)
  let res := nativeActualGroundSectionsMap k (nativePushPullLineUnit Dord.subschemeι Lord)
  let V := (Scheme.Modules.pullback J.subschemeι).obj M
  ∃ (eSource : Γ(Lord,⊤) ≃ₗ[k] Γ(nativePushPullLine J.subschemeι M,⊤))
      (eTarget : Γ(nativePushPullLine Dord.subschemeι Lord,⊤) ≃ₗ[k]
        Γ(nativePushPullLine (I ⊔ J).subschemeι M,⊤))
      (eT : Γ(nativePushPullLine (I ⊔ J).subschemeι M,⊤) ≃ₗ[k] Layer k d),
    (∀ a, eTarget (res a) = g (eSource a)) ∧
    (LinearMap.range res).map (eTarget.trans eT).toLinearMap =
      (LinearMap.range g).map eT.toLinearMap ∧
    (LinearMap.range g).map eT.toLinearMap =
      LinearMap.range (topJetTrace (fun a : s => n a.val) (fun a : s => p a.val) d) ∧
    Nonempty (Γ(Lminus,⊤) ≃ₗ[k] LinearMap.ker g) ∧
    Nonempty (Cohomology Lord 1 ≃ₗ[k] Cohomology V 1)

theorem actual_native_ordinary_inner_glued_comparison
    (k : Type u) [Field k] [Infinite k] {X B E O Eord : Scheme.{u}}
    (rX : X ⟶ Spec (CommRingCat.of k)) (I J : X.IdealSheafData) (M : X.Modules)
    (rB : B ⟶ Spec (CommRingCat.of k)) (b : B ⟶ E)
    (w : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k))
    (D : B.IdealSheafData) (L : B.Modules)
    (rO : O ⟶ Spec (CommRingCat.of k)) (bOrd : O ⟶ Eord)
    (wOrd : Eord ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k))
    (Dord : O.IdealSheafData) (Lord Lminus : O.Modules)
    {ν : Type w} (s : Finset ν) (p : ν → k × k) (n : ν → ℕ) (d : ℕ)
    (hSquare : ActualCentralVerticalRestrictionSquare k rX rB I J D M L)
    (hTop : NativeCanonicalAttachingTopLayerComparison k rB b w D L s p n d)
    (hGamma : SelectedComponentGammaHOneResult k (J.subschemeι ≫ rX)
      ((Scheme.Modules.pullback J.subschemeι).obj M) s p n d)
    (hOrd : OrdinaryCanonicalAttachingDefects k rO bOrd wOrd Dord Lord Lminus
      (Finset.univ : Finset s) (fun a : s => p a.val) (fun a : s => n a.val) d) :
    OrdinaryInnerGluedComparison k rX I J M rO Dord Lord Lminus s p n d := by
  classical
  unfold OrdinaryInnerGluedComparison
  intro overX overO overJ g res V
  let _ : X.Over (Spec (CommRingCat.of k)) := overX
  let _ : O.Over (Spec (CommRingCat.of k)) := overO
  let _ : J.subscheme.Over (Spec (CommRingCat.of k)) := overJ
  let _ : B.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
  obtain ⟨eSource,eTarget,hSq⟩ := hSquare
  obtain ⟨eR,hR,eTrace,eB,_hRead,hValues,_hRange⟩ :=
    actual_native_attaching_trace_image k rB b w D L s p n d hTop
  let eS := (nativeAttachingPulledLineCoefficientIso k rB D L d eR hR eTrace).trans
      (nativeRetainedBinaryFormEquiv k d).symm
  unfold OrdinaryCanonicalAttachingDefects at hOrd
  obtain ⟨hOrdRange,⟨eMinus⟩,_hPos,_hNeg,⟨eGammaOrd⟩,_hFin,_hTargetDim,_hCodim⟩ := hOrd
  unfold OrdinaryCanonicalAttachingRange at hOrdRange
  obtain ⟨eRord,hRord,eTraceOrd,eBord,_hReadOrd,hValuesOrd,_hRangeOrd⟩ := hOrdRange
  let eSord := (nativeAttachingPulledLineCoefficientIso k rO Dord Lord d eRord hRord eTraceOrd).trans
      (nativeRetainedBinaryFormEquiv k d).symm
  let f := topJetTrace (fun a : s => n a.val) (fun a : s => p a.val) d
  let eK := univJetKernelEquiv k (fun a : s => n a.val) (fun a : s => p a.val) (d+1)
  let eSrc := (eBord.trans eK).trans (eB.symm.trans eSource.symm)
  let eTgt := eSord.trans (eS.symm.trans eTarget.symm)
  let eLayer := eTarget.trans eS
  have hSrc (x : Γ(Lord,⊤)) : eB (eSource (eSrc x)) = eK (eBord x) := by
    simp only [eSrc,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  have hTgt (x : Γ(nativePushPullLine Dord.subschemeι Lord,⊤)) :
      eLayer (eTgt x) = eSord x := by
    simp only [eLayer,eTgt,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  have hSq' (x : Γ(nativePushPullLine J.subschemeι M,⊤)) :
      eTarget (g x) = nativeActualGroundSectionsMap k (nativePushPullLineUnit D.subschemeι L) (eSource x) := hSq x
  have hGlobal (x : Γ(nativePushPullLine J.subschemeι M,⊤)) :
      eLayer (g x) = f (eB (eSource x)) := by
    change eS (eTarget (g x)) = _
    rw [hSq' x]
    exact hValues (eSource x)
  have hOrdValue (x : Γ(Lord,⊤)) : eSord (res x) = f (eK (eBord x)) := by
    have h := hValuesOrd x
    change eSord (res x) = (eBord x).val (Fin.last d) at h
    calc
      eSord (res x) = (eBord x).val (Fin.last d) := h
      _ = f (eK (eBord x)) := by
        change (eBord x).val (Fin.last d) = (eK (eBord x)).val (Fin.last d)
        rw [actual_univ_jet_kernel_value]
  have hComm (x : Γ(Lord,⊤)) : eTgt (res x) = g (eSrc x) := by
    apply eLayer.injective
    rw [hTgt,hGlobal,hSrc,hOrdValue]
  have hGRange : (LinearMap.range g).map eLayer.toLinearMap = LinearMap.range f := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨eB (eSource x),(hGlobal x).symm⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨x,rfl⟩ := (eSource.trans eB).surjective z
      exact ⟨g x,⟨x,rfl⟩,hGlobal x⟩
  have hOrdMap : (LinearMap.range res).map (eTgt.trans eLayer).toLinearMap =
      (LinearMap.range g).map eLayer.toLinearMap := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨g (eSrc x),⟨eSrc x,rfl⟩,by
        change eLayer (g (eSrc x)) = eLayer (eTgt (res x))
        rw [hComm]⟩
    · rintro ⟨_,⟨z,rfl⟩,rfl⟩
      obtain ⟨x,rfl⟩ := eSrc.surjective z
      exact ⟨res x,⟨x,rfl⟩,by change eLayer (eTgt (res x)) = eLayer (g (eSrc x)); rw [hComm]⟩
  obtain ⟨⟨eGamma⟩,_hFinite,_hRank⟩ := hGamma
  let eC := univJetCokernelEquiv k (fun a : s => n a.val) (fun a : s => p a.val) (d+1)
  exact ⟨eSrc,eTgt,eLayer,hComm,hOrdMap,hGRange,
    ⟨eMinus.trans (nativeLinearKernelEquivOfSquare res g eSrc eTgt hComm)⟩,
    ⟨eGammaOrd.trans (eC.trans eGamma.symm)⟩⟩

end
end BiranII.NativeOrdinaryInnerGluedComparison
