import BiranIINativeOrdinaryInnerGluedComparison
import BiranIINativeTopJetTraceDefects

/-! For the actual ordinary marked inner plane of the original
simultaneous gluing, use the existing canonical native attaching
restriction square on precisely that plane. It identifies the
literal lower weighted line with the original lower polynomial
kernel at EVERY degree, including zero, by the same restriction
kernel (no negative Fin3 specialization). Keep the actual
attaching P^1, twist identification and readback of every section. -/
namespace BiranII.NativeOriginalOrdinaryInnerExactTrace
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open NativeClosedLineDiagram NativePushforwardGlobalSectionsCokernel
open OriginalOrdinaryPlaneAttachingDefects OriginalOrdinaryPlaneAttachingMarkedRestriction
open NativeOrdinaryInnerGluedComparison NativeAttachingTopLayerComparison
open NativeRetainedBinaryFormEquiv NativeTopJetTraceMotion NativeTopJetTraceDefects
open NativeLinearKernelCokernelSquare ProjectiveLabelledHyperplaneMap
open Module LinearMap
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_native_original_ordinary_inner_exact_trace
    (k : Type u) [Field k] [Infinite k] {B E : Scheme.{u}}
    (rB : B ⟶ Spec (CommRingCat.of k)) (b : B ⟶ E)
    (wP : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k))
    (D : B.IdealSheafData) (L Lminus : B.Modules)
    {ν : Type w} [Fintype ν] (p : ν → k × k) (n : ν → ℕ) (d : ℕ)
    (hOrd : OrdinaryCanonicalAttachingDefects k rB b wP D L Lminus
      (Finset.univ : Finset ν) p n d) :
    let _ : B.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
    let res := nativeActualGroundSectionsMap k (nativePushPullLineUnit D.subschemeι L)
    ∃ (eR : D.subscheme ≅ Proj (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k))
      (hR : eR.hom ≫ Proj.toSpecCoeff (R := k) (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) =
        D.subschemeι ≫ rB)
      (eTrace : (Scheme.Modules.pullback D.subschemeι).obj L ≅
        (Scheme.Modules.pullback eR.hom).obj (Proj.twistingSheaf
          (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) (d : ℤ)))
      (eB : Γ(L,⊤) ≃ₗ[k] ker (atSites n p (d+1))),
      eR.hom ≫ projectiveLabelledHyperplane (k := k) (none : Option (Fin 2)) =
        (D.subschemeι ≫ b) ≫ wP ∧
      Nonempty (Γ(Lminus,⊤) ≃ₗ[k] ker (atSites n p d)) ∧
      Nonempty (Cohomology L 1 ≃ₗ[k] (Targets k n ⧸ range (atSites n p (d+1)))) ∧
      let eS := (nativeAttachingPulledLineCoefficientIso k rB D L d eR hR eTrace).trans
        (nativeRetainedBinaryFormEquiv k d).symm
      ∀ x : Γ(L,⊤), eS (res x) = topJetTrace n p d (eB x) := by
  classical
  intro overB res
  let _ : B.Over (Spec (CommRingCat.of k)) := overB
  unfold OrdinaryCanonicalAttachingDefects at hOrd
  obtain ⟨hRange,⟨eMinus⟩,_hPos,_hNeg,⟨eGamma⟩,_hFin,_hTarget,_hCodim⟩ := hOrd
  unfold OrdinaryCanonicalAttachingRange at hRange
  obtain ⟨eR,hR,eTrace,eB,hRead,hValues,_hImage⟩ := hRange
  let eS := (nativeAttachingPulledLineCoefficientIso k rB D L d eR hR eTrace).trans
    (nativeRetainedBinaryFormEquiv k d).symm
  let e₀ := univJetKernelEquiv k n p (d+1)
  let e := eB.trans e₀
  have hVal (x : Γ(L,⊤)) : eS (res x) = topJetTrace n p d (e x) := by
    have h := hValues x
    change eS (res x) = (eB x).val (Fin.last d) at h
    have h0 : (e x).val = (eB x).val :=
      actual_univ_jet_kernel_value k n p (d+1) (eB x)
    change eS (res x) = (e x).val (Fin.last d)
    rw [h0]
    exact h
  let eK := nativeLinearKernelEquivOfSquare res (topJetTrace n p d) e eS hVal
  let eβ := eMinus.trans (eK.trans (actual_topJetTrace_kernel_lower_equiv n p d))
  let eγ := eGamma.trans (univJetCokernelEquiv k n p (d+1))
  exact ⟨eR,hR,eTrace,e,hRead,⟨eβ⟩,⟨eγ⟩,hVal⟩

end
end BiranII.NativeOriginalOrdinaryInnerExactTrace
