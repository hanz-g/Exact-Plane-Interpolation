import BiranIIActualNativeCollisionJetReadback
import BiranIINativeWeightedLineKernel
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! For all rational marks of the very same original affine chart,
the literal native simultaneous tuple evaluation on an arbitrary
submodule of the original global sections has the exact chart kernel
and the full sum of native target lengths. No distinctness hypothesis
is needed for the tuple itself. -/
namespace BiranII.NativeOriginalCollisionTupleReadback
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules Module LinearMap
open NativeOriginalCollisionJetReadback NativeGlobalAffineFrameMarkedEvaluation
open NativeClosedLineDiagram NativeWeightedLineKernel NativePushforwardGlobalSectionsCokernel
open EPIPaperI.CriticalNativeUnitPullbackStructural
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_collision_chart_mark_over_ground
    {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k))
    (v : Spec (CommRingCat.of A) ⟶ Y)
    (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (q : A →ₐ[k] k) :
    (Spec.map (CommRingCat.ofHom q.toRingHom) ≫ v) ≫ π = 𝟙 (Spec (CommRingCat.of k)) := by
  have h : CommRingCat.ofHom (algebraMap k A) ≫ CommRingCat.ofHom q.toRingHom =
      𝟙 (CommRingCat.of k) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change q (algebraMap k A x) = x
    exact (q.commutes x).trans (Algebra.algebraMap_self_apply x)
  rw [Category.assoc,hv,← Spec.map_comp,h,Spec.map_id]

theorem actual_native_collision_tuple_readback
    (k A : Type u) [Field k] [CommRing A] [Algebra k A]
    {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of k))]
    (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
    (hv : v ≫ (Y ↘ Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (M : Y.Modules) (e : (pullback v).obj M ≅ nativeUnit (Spec (CommRingCat.of A)))
    (φ : MvPolynomial (Fin 2) k →ₐ[k] A) (hφ : φ.toRingHom.Etale)
    (V : Submodule k Γ(M,⊤)) {I : Type w} [Fintype I]
    (q : I → A →ₐ[k] k) (n : I → ℕ) :
    let m (i : I) := Spec.map (CommRingCat.ofHom (q i).toRingHom) ≫ v
    let C : V →ₗ[k] A := (nativeActualGlobalAffineFrameCoefficientMap k A v hv M e).comp V.subtype
    let D := (nativeGroundWeightedTupleEval k (Finset.univ : Finset I) (fun i => (m i).ker) n M).comp V.subtype
    let W := ∀ i : (Finset.univ : Finset I), Γ(nativePushPullLine ((m i.val).ker^n i.val).subschemeι M,⊤)
    ker D = fatAtMany (_root_.id : (A →ₐ[k] k) → A →ₐ[k] k) C n q ∧
      Module.Finite k W ∧ finrank k W = jetLength n := by
  classical
  intro m C D W
  let _ : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have hm (i : I) : m i ≫ (Y ↘ Spec (CommRingCat.of k)) = 𝟙 (Spec (CommRingCat.of k)) :=
    actual_native_collision_chart_mark_over_ground (Y ↘ Spec (CommRingCat.of k)) v hv (q i)
  let _ : ∀ i, IsClosedImmersion (m i) := fun i =>
    isClosedImmersion_of_comp_eq_id (Y ↘ Spec (CommRingCat.of k)) (m i) (hm i)
  have hOne (i : I) := actual_native_collision_marked_jet_readback k A v hv M e φ hφ
    (m i) (q i) rfl (n i) V
  have hAt (i : I) (s : V) :
      (nativePushPullLineUnit ((m i).ker^n i).subschemeι M).app ⊤ s.val = 0 ↔
        C s ∈ (RingHom.ker (q i).toRingHom)^n i := by
    have h := congrArg (fun S : Submodule k V => s ∈ S) (hOne i).1
    rw [LinearMap.mem_ker] at h
    exact Iff.of_eq h
  have hKer : ker D = fatAtMany (_root_.id : (A →ₐ[k] k) → A →ₐ[k] k) C n q := by
    ext s
    rw [LinearMap.mem_ker,mem_fatAtMany]
    constructor
    · intro h i
      exact (hAt i s).mp (congrFun h ⟨i,Finset.mem_univ i⟩)
    · intro h
      funext i
      exact (hAt i.val s).mpr (h i.val)
  let _ : ∀ i : (Finset.univ : Finset I),
      Module.Finite k Γ(nativePushPullLine ((m i.val).ker^n i.val).subschemeι M,⊤) :=
    fun i => (hOne i.val).2.1
  have hFin : Module.Finite k W := inferInstanceAs (Module.Finite k
    (∀ i : (Finset.univ : Finset I), Γ(nativePushPullLine ((m i.val).ker^n i.val).subschemeι M,⊤)))
  refine ⟨hKer,hFin,?_⟩
  calc
    finrank k W = ∑ i : (Finset.univ : Finset I),
      finrank k Γ(nativePushPullLine ((m i.val).ker^n i.val).subschemeι M,⊤) :=
      Module.finrank_pi_fintype k
    _ = ∑ i : (Finset.univ : Finset I), tri (n i.val) :=
      Finset.sum_congr rfl (fun i _ => (hOne i.val).2.2)
    _ = jetLength n := Finset.sum_attach (Finset.univ : Finset I) (fun i => tri (n i))

end
end BiranII.NativeOriginalCollisionTupleReadback
