import BiranIINativeAttachingTopLayerComparison
import BiranIINativeRetainedBinaryFormEquiv
import BiranIINativeTopJetTraceMotion

/-! Actual image subspace of the ACTUAL native attaching map in its
ordered coefficient basis, not just its dimension. This is the exact
bridge to the existing transversality theorem for top-jet traces. -/
namespace BiranII.NativeAttachingTraceImage
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open BiranII BiranII.NativeClosedLineDiagram BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeAttachingTopLayerComparison BiranII.NativeRetainedBinaryFormEquiv
open BiranII.NativeTopJetTraceMotion BiranII.ProjectiveLabelledHyperplaneMap
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_attaching_trace_image
    (k : Type u) [Field k] [Infinite k] {B : Scheme.{u}}
    (rB : B ⟶ Spec (CommRingCat.of k)) {E : Scheme.{u}} (b : B ⟶ E)
    (w : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k))
    (D : B.IdealSheafData) (L : B.Modules)
    {ι : Type v} (s : Finset ι) (p : ι → k × k) (n : ι → ℕ) (d : ℕ)
    (h : NativeCanonicalAttachingTopLayerComparison k rB b w D L s p n d) :
    let _ : B.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
    let res := nativeActualGroundSectionsMap k (nativePushPullLineUnit D.subschemeι L)
    let f := topJetTrace (fun a : s => n a.val) (fun a : s => p a.val) d
    ∃ (eR : D.subscheme ≅ Proj (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k))
      (hR : eR.hom ≫ Proj.toSpecCoeff (R := k) (MvPolynomial.homogeneousSubmodule
          {a : Option (Fin 2) // a ≠ none} k) = D.subschemeι ≫ rB)
      (eTrace : (pullback D.subschemeι).obj L ≅ (pullback eR.hom).obj (Proj.twistingSheaf
        (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) (d : ℤ)))
      (eB : Γ(L,⊤) ≃ₗ[k] LinearMap.ker
        (atSites (fun a : s => n a.val) (fun a : s => p a.val) (d+1))),
      eR.hom ≫ projectiveLabelledHyperplane (k := k) (none : Option (Fin 2)) =
        (D.subschemeι ≫ b) ≫ w ∧
      let eS := (nativeAttachingPulledLineCoefficientIso k rB D L d eR hR eTrace).trans
        (nativeRetainedBinaryFormEquiv k d).symm
      (∀ t : Γ(L,⊤), eS (res t) = f (eB t)) ∧
      (LinearMap.range res).map eS.toLinearMap = LinearMap.range f := by
  intro overB res f
  let _ : B.Over (Spec (CommRingCat.of k)) := overB
  unfold NativeCanonicalAttachingTopLayerComparison at h
  obtain ⟨eR,hR,eTrace,eB,hRead,hS⟩ := h
  let eS := nativeAttachingPulledLineCoefficientIso k rB D L d eR hR eTrace
  let F := nativeRetainedBinaryFormEquiv k d
  let e := eS.trans F.symm
  have hm (t : Γ(L,⊤)) : e (res t) = f (eB t) := by
    apply F.injective
    change F (F.symm (eS (res t))) = F ((eB t).val (Fin.last d))
    rw [F.apply_symm_apply]
    apply Subtype.ext
    exact (hS t).trans
      (actual_native_retained_binary_form_equiv_value k d ((eB t).val (Fin.last d))).symm
  refine ⟨eR,hR,eTrace,eB,hRead,hm,?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨y,hy,he⟩ := Submodule.mem_map.mp hz
    obtain ⟨t,rfl⟩ := LinearMap.mem_range.mp hy
    exact LinearMap.mem_range.mpr ⟨eB t,(hm t).symm.trans he⟩
  · intro hz
    obtain ⟨c,rfl⟩ := LinearMap.mem_range.mp hz
    obtain ⟨t,rfl⟩ := eB.surjective c
    exact Submodule.mem_map.mpr ⟨res t,LinearMap.mem_range_self _ _,hm t⟩

end
end BiranII.NativeAttachingTraceImage
