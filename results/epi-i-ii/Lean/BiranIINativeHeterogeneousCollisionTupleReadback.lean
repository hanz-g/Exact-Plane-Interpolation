import BiranIIActualNativeCollisionTupleReadback
import BiranIIActualNativeEtaleCollisionFrame
import BiranIISimultaneous

/-! Same original heterogeneous charts, same labelled new points and
same native line: the original tuple of marked adjunction units has
exactly the flattened chart-Hasse kernel and full native jet length.
Only the already strict single-mark readback is used at each chart;
no independent section space or reselected mark is introduced. -/
namespace BiranII.NativeHeterogeneousCollisionTupleReadback
open AlgebraicGeometry CategoryTheory Scheme.Modules Module LinearMap
open NativeOriginalCollisionTupleReadback NativeOriginalCollisionJetReadback
open NativeGlobalAffineFrameMarkedEvaluation NativeClosedLineDiagram
open NativeWeightedLineKernel NativePushforwardGlobalSectionsCokernel
open EPIPaperI.CriticalNativeUnitPullbackStructural
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_heterogeneous_collision_tuple_readback
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of k))]
    {I : Type u} [Fintype I] {C : I → Type u} [∀ i, Fintype (C i)]
    (A : I → CommAlgCat.{u} k)
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ (Y ↘ Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (M : Y.Modules) (e : ∀ i, (pullback (v i)).obj M ≅ nativeUnit (Spec (CommRingCat.of (A i))))
    (φ : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i) (hφ : ∀ i, (φ i).toRingHom.Etale)
    (T : ∀ i, Frame k (A i)) (hSpan : ∀ i q, cotangentSpan (T i) q)
    (V : Submodule k Γ(M,⊤)) (q : ∀ z : Σ i,C i, A z.1 →ₐ[k] k) (n : ∀ i, C i → ℕ) :
    let m (z : Σ i,C i) := Spec.map (CommRingCat.ofHom (q z).toRingHom) ≫ v z.1
    let c (i : I) : V →ₗ[k] A i :=
      (nativeActualGlobalAffineFrameCoefficientMap k (A i) (v i) (hv i) M (e i)).comp V.subtype
    let D := (nativeGroundWeightedTupleEval k (Finset.univ : Finset (Σ i,C i))
      (fun z => (m z).ker) (allOrders n) M).comp V.subtype
    let W := ∀ z : (Finset.univ : Finset (Σ i,C i)),
      Γ(nativePushPullLine ((m z.val).ker^allOrders n z.val).subschemeι M,⊤)
    let E : V →ₗ[k] Targets k (allOrders n) :=
      LinearMap.pi fun z => LinearMap.pi fun j =>
        chartSymbol (T z.1) (_root_.id : (A z.1 →ₐ[k] k) → A z.1 →ₐ[k] k)
          (c z.1) (q z) j.val
    ker D = ker E ∧ Module.Finite k W ∧ finrank k W = jetLength (allOrders n) := by
  classical
  intro m c D W E
  let _ : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have hm (z : Σ i,C i) : m z ≫ (Y ↘ Spec (CommRingCat.of k)) =
      𝟙 (Spec (CommRingCat.of k)) :=
    actual_native_collision_chart_mark_over_ground (Y ↘ Spec (CommRingCat.of k))
      (v z.1) (hv z.1) (q z)
  let _ : ∀ z, IsClosedImmersion (m z) := fun z =>
    isClosedImmersion_of_comp_eq_id (Y ↘ Spec (CommRingCat.of k)) (m z) (hm z)
  have hOne (z : Σ i,C i) := actual_native_collision_marked_jet_readback
    k (A z.1) (v z.1) (hv z.1) M (e z.1) (φ z.1) (hφ z.1) (m z) (q z) rfl
      (allOrders n z) V
  have hAt (z : Σ i,C i) (x : V) :
      (nativePushPullLineUnit ((m z).ker^allOrders n z).subschemeι M).app ⊤ x.val = 0 ↔
        ∀ j < allOrders n z,
          chartSymbol (T z.1) (_root_.id : (A z.1 →ₐ[k] k) → A z.1 →ₐ[k] k)
            (c z.1) (q z) j x = 0 := by
    have hF := flag_is_fat (_root_.id : (A z.1 →ₐ[k] k) → A z.1 →ₐ[k] k)
      (c z.1) (T z.1) (q z) (cotangent_euler (T z.1) (q z) (hSpan z.1 (q z))) (allOrders n z)
    have hK := (hOne z).1.trans hF.symm
    have hMem := congrArg (fun S : Submodule k V => x ∈ S) hK
    rw [LinearMap.mem_ker] at hMem
    exact (Iff.of_eq hMem).trans (flag_membership _ _ _)
  have hKernel : ker D = ker E := by
    ext x
    rw [mem_ker,mem_ker]
    constructor
    · intro h
      funext z j
      exact (hAt z x).mp (congrFun h ⟨z,Finset.mem_univ z⟩) j.val j.isLt
    · intro h
      funext z
      exact (hAt z.val x).mpr (fun j hj => congrFun (congrFun h z.val) ⟨j,hj⟩)
  let _ : ∀ z : (Finset.univ : Finset (Σ i,C i)),
      Module.Finite k Γ(nativePushPullLine ((m z.val).ker^allOrders n z.val).subschemeι M,⊤) :=
    fun z => (hOne z.val).2.1
  have hFin : Module.Finite k W := inferInstanceAs (Module.Finite k
    (∀ z : (Finset.univ : Finset (Σ i,C i)),
      Γ(nativePushPullLine ((m z.val).ker^allOrders n z.val).subschemeι M,⊤)))
  refine ⟨hKernel,hFin,?_⟩
  calc
    finrank k W = ∑ z : (Finset.univ : Finset (Σ i,C i)),
        finrank k Γ(nativePushPullLine ((m z.val).ker^allOrders n z.val).subschemeι M,⊤) :=
      Module.finrank_pi_fintype k
    _ = ∑ z : (Finset.univ : Finset (Σ i,C i)), tri (allOrders n z.val) :=
      Finset.sum_congr rfl (fun z _ => (hOne z.val).2.2)
    _ = jetLength (allOrders n) := Finset.sum_attach (Finset.univ : Finset (Σ i,C i))
      (fun z => tri (allOrders n z))

end
end BiranII.NativeHeterogeneousCollisionTupleReadback
