import BiranIIActualOriginalCollisionAllDegree
import BiranIINativeOfficialOrdinaryMarkedWeightedKernelReadback

/-! Literal native common order flag on the same original rational
marks, including the complete series. The existing official ordinary
weighted-blowup kernel equivalence identifies v(alpha) with the
actual weighted H0 on that very blowup, at every alpha including
zero. This is the outer H_J used by the original fixed-twist B(k). -/
namespace BiranII.NativeOriginalCollisionCommonOrderReadback
open AlgebraicGeometry CategoryTheory Scheme.Modules Module LinearMap
open NativeOriginalCollisionAllDegree NativeWeightedLineKernel
open NativeOfficialOrdinaryMarkedWeightedKernelReadback NativeClosedLineDiagram
open NativePushforwardGlobalSectionsCokernel
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_original_collision_common_order_kernel
    {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of k))]
    (M : Y.Modules) (V : Submodule k Γ(M,⊤)) {I : Type w} [Fintype I]
    (m : I → (Spec (CommRingCat.of k) ⟶ Y)) (α : I → ℕ) :
    (⨅ i, actualCollisionOrderFlag k M V (m i) (α i)) =
      ker ((nativeGroundWeightedTupleEval k (Finset.univ : Finset I)
        (fun i => (m i).ker) α M).comp V.subtype) := by
  ext x
  rw [Submodule.mem_iInf,mem_ker]
  constructor
  · intro h
    funext i
    have hi := h i.val
    change ((nativeActualGroundSectionsMap k
      (nativePushPullLineUnit ((m i.val).ker^α i.val).subschemeι M)).comp V.subtype) x = 0 at hi
    exact hi
  · intro h i
    change ((nativeActualGroundSectionsMap k
      (nativePushPullLineUnit ((m i).ker^α i).subschemeι M)).comp V.subtype) x = 0
    exact congrFun h ⟨i,Finset.mem_univ i⟩

theorem actual_original_collision_complete_common_order_hZero
    {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of k))]
    [SmoothOfRelativeDimension 2 (Y ↘ Spec (CommRingCat.of k))]
    [IsSeparated (Y ↘ Spec (CommRingCat.of k))]
    (M : Y.Modules) (hM : HasNativeCofinalFrames M) {I : Type w} [Fintype I]
    (m : I → (Spec (CommRingCat.of k) ⟶ Y))
    (hm : ∀ i, m i ≫ (Y ↘ Spec (CommRingCat.of k)) = 𝟙 (Spec (CommRingCat.of k)))
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k))) (α : I → ℕ) :
    let D : Y.IdealSheafData := ⨅ i, (m i).ker
    let β := D.blowupToBase
    let K : Y.IdealSheafData := ∏ i, (m i).ker^(α i)
    let _ : D.blowup.Over (Spec (CommRingCat.of k)) := ⟨β ≫ (Y ↘ Spec (CommRingCat.of k))⟩
    let L := siteTensor ((pullback β).obj M) (K.comap β).sheaf
    finrank k (⨅ i, actualCollisionOrderFlag k M (⊤ : Submodule k Γ(M,⊤)) (m i) (α i) :
      Submodule k (⊤ : Submodule k Γ(M,⊤))) = finrank k Γ(L,⊤) := by
  classical
  intro D β K _ L
  let V : Submodule k Γ(M,⊤) := ⊤
  let T := nativeGroundWeightedTupleEval k (Finset.univ : Finset I) (fun i => (m i).ker) α M
  let W := ∀ a : (Finset.univ : Finset I), Γ(nativePushPullLine (((m a.val).ker^α a.val).subschemeι) M,⊤)
  let a : V ≃ₗ[k] Γ(M,⊤) := Submodule.topEquiv
  let b : W ≃ₗ[k] W := LinearEquiv.refl k W
  let g := T.comp V.subtype
  have hg (x : V) : b (T (a x)) = g x := rfl
  obtain ⟨e,_he⟩ := actual_native_official_ordinary_marked_weighted_kernel_readback
    (Y ↘ Spec (CommRingCat.of k)) m hm distinct M hM α a b g hg
  have hK : (⨅ i, actualCollisionOrderFlag k M V (m i) (α i)) = ker g :=
    actual_original_collision_common_order_kernel (k := k) M V m α
  calc
    _ = finrank k (ker g) := congrArg (fun S : Submodule k V => finrank k S) hK
    _ = _ := e.finrank_eq.symm

end
end BiranII.NativeOriginalCollisionCommonOrderReadback
