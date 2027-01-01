import BiranIIActualNativeEtaleCollisionFrame
import BiranIIActualNativeCollisionAffineCoefficient
import BiranIIActualNativeCollisionTupleReadback
import BiranIIOriginalCollisionRankDefect
import BiranIICollide
import BiranIISymbols

/-! Actual original Prop. 5.1 on one fixed framed étale chart. The
outer h_j are computed from the actual order kernels on the given
native linear subspace, the c_j from the actual filtered tangent jet
image. The original all-degree rank lemma supplies the sole rank
estimate; all actual native kernels and target lengths are read back
on the same chart. No fixed cutoff or rank hypothesis. -/
namespace BiranII.NativeOriginalCollisionAllDegree
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules Module LinearMap EPI.ActualOpenDualFrame
open NativeOriginalEtaleCollisionFrame NativeOriginalCollisionAffineCoefficient
open NativeOriginalCollisionJetReadback NativeOriginalCollisionTupleReadback
open NativeGlobalAffineFrameMarkedEvaluation NativeClosedLineDiagram NativeWeightedLineKernel
open NativePushforwardGlobalSectionsCokernel OriginalCollisionRankDefect
open EPIPaperI.CriticalNativeUnitPullbackStructural
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

def actualCollisionOrderFlag
    (k : Type u) [Field k] {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of k))]
    (M : Y.Modules) (V : Submodule k Γ(M,⊤))
    (m : Spec (CommRingCat.of k) ⟶ Y) (j : ℕ) : Submodule k V :=
  ker ((nativeActualGroundSectionsMap k (nativePushPullLineUnit (m.ker^j).subschemeι M)).comp V.subtype)

def actualCollisionOuterGradedSize
    (k : Type u) [Field k] {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of k))]
    (M : Y.Modules) (V : Submodule k Γ(M,⊤))
    (m : Spec (CommRingCat.of k) ⟶ Y) (j : ℕ) : ℕ :=
  finrank k (actualCollisionOrderFlag k M V m j) -
    finrank k (actualCollisionOrderFlag k M V m (j+1))

def actualCollisionInnerGradedSize
    {k : Type u} [Field k] {I : Type w}
    (n : I → ℕ) (p : I → k × k) (j : ℕ) : ℕ :=
  finrank k (range (atSites n p (j+1))) - finrank k (range (atSites n p j))

def actualCollisionMarkedTupleBounds
    {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of k))]
    (M : Y.Modules) (V : Submodule k Γ(M,⊤))
    {I : Type w} [Fintype I] (m : I → (Spec (CommRingCat.of k) ⟶ Y)) (n : I → ℕ)
    (h c : ℕ → ℕ) (s : ℕ) : Prop :=
    let D := (nativeGroundWeightedTupleEval k (Finset.univ : Finset I) (fun i => (m i).ker) n M).comp V.subtype
    let W := ∀ i : (Finset.univ : Finset I), Γ(nativePushPullLine ((m i.val).ker^n i.val).subschemeι M,⊤)
    let K := ∑ j ∈ Finset.range s, (h j-c j)
    let C := ∑ j ∈ Finset.range s, (c j-h j)
    Module.Finite k W ∧ finrank k W = jetLength n ∧
      finrank k (ker D) ≤ K ∧ finrank k (W ⧸ range D) ≤ C ∧
      K - finrank k (ker D) = C - finrank k (W ⧸ range D) ∧
      K - finrank k (ker D) = finrank k (range D) - ∑ j ∈ Finset.range s, min (h j) (c j) ∧
      ((∀ j < s, h j ≤ c j) ∨ (∀ j < s, c j ≤ h j) →
        finrank k (range D) = min (finrank k V) (finrank k W))

theorem actual_original_collision_all_degree_on_chart
    {k A : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Uncountable k]
    [CommRing A] [Algebra k A] [IsDomain A] [Algebra.FiniteType k A]
    {Y : Scheme.{u}} [IsIntegral Y] [Y.Over (Spec (CommRingCat.of k))]
    (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
    (hv : v ≫ (Y ↘ Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (M : Y.Modules) (hM : HasNativeCofinalFrames M)
    (e : (pullback v).obj M ≅ nativeUnit (Spec (CommRingCat.of A)))
    (φ : MvPolynomial (Fin 2) k →ₐ[k] A) (hφ : φ.toRingHom.Etale)
    (m : Spec (CommRingCat.of k) ⟶ Y) [IsClosedImmersion m]
    (q₀ : A →ₐ[k] k) (hm : Spec.map (CommRingCat.ofHom q₀.toRingHom) ≫ v = m)
    (V : Submodule k Γ(M,⊤)) [FiniteDimensional k V]
    {I : Type w} [Fintype I] (n : I → ℕ) (p : I → k × k) (hp : Function.Injective p) :
    let h := actualCollisionOuterGradedSize k M V m
    let c := actualCollisionInnerGradedSize n p
    ∃ s : ℕ, (∀ j ≥ s, h j = 0 ∧ c j = 0) ∧
      (∑ j ∈ Finset.range s, h j) = finrank k V ∧
      (∑ j ∈ Finset.range s, c j) = jetLength n ∧
      principalOn (chartEval (_root_.id : (A →ₐ[k] k) → A →ₐ[k] k))
        (fun q : I → A →ₐ[k] k => Function.Injective q ∧
          actualCollisionMarkedTupleBounds M V
            (fun i => Spec.map (CommRingCat.ofHom (q i).toRingHom) ≫ v) n h c s) := by
  classical
  intro h c
  let _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let qx : Spec (CommRingCat.of A) := PrimeSpectrum.comap q₀.toRingHom (⊥ : PrimeSpectrum k)
  have hV : (v.opensRange : Set Y).Nonempty := ⟨v qx,Scheme.Hom.mem_opensRange.mpr ⟨qx,rfl⟩⟩
  let C : V →ₗ[k] A := (nativeActualGlobalAffineFrameCoefficientMap k A v hv M e).comp V.subtype
  have hC : Function.Injective C :=
    (actual_native_global_affine_frame_coefficient_injective k A v hv hV M hM e).comp
      (Submodule.subtype_injective V)
  obtain ⟨T,_hx,_hy,hSpan⟩ := actual_native_etale_collision_frame φ hφ
  let ev : (A →ₐ[k] k) → A →ₐ[k] k := _root_.id
  have sep : ∀ a : A, (∀ z, ev z a = 0) → a = 0 := fun a ha => affine_separates a ha
  let F := chartSymbol T ev C q₀
  let J := layerAt n p
  have hFlag (j : ℕ) : actualCollisionOrderFlag k M V m j = orderFlag F j := by
    have f := (actual_native_collision_marked_jet_readback k A v hv M e φ hφ m q₀ hm j V).1
    exact f.trans (flag_is_fat ev C T q₀ (cotangent_euler T q₀ (hSpan q₀)) j).symm
  have hH (j : ℕ) : h j = outerSize F j := by
    change finrank k (actualCollisionOrderFlag k M V m j) -
      finrank k (actualCollisionOrderFlag k M V m (j+1)) = outerSize F j
    rw [hFlag j,hFlag (j+1)]
    have f := initial_step F j
    omega
  have hJ (j : ℕ) : c j = innerSize J j := by
    change finrank k (range (atSites n p (j+1))) -
      finrank k (range (atSites n p j)) = innerSize J j
    rw [← previous_sites n p (j+1),← previous_sites n p j]
    have f : innerSize J j + finrank k (previous (layerAt n p) j) =
        finrank k (previous (layerAt n p) (j+1)) := symbol_step J j
    exact Nat.sub_eq_of_eq_add f.symm
  obtain ⟨s,hEx,P,hP,hTest⟩ :=
    all_degree_collision ev C T q₀ n p hC sep hSpan hp
  have hEx' : exhausted F J s := hEx
  obtain ⟨hsH,hsJ⟩ := exhaust_totals F J hEx'
  have hSumH : ∑ j ∈ Finset.range s, h j = finrank k V :=
    (Finset.sum_congr rfl (fun j _ => hH j)).trans hsH
  have hSumJ : ∑ j ∈ Finset.range s, c j = jetLength n :=
    (Finset.sum_congr rfl (fun j _ => hJ j)).trans (hsJ.trans (target_dimension k n))
  refine ⟨s,fun j hj => ?_,hSumH,hSumJ,⟨P,hP,?_⟩⟩
  · rw [hH j,hJ j]
    exact exhaust_tail F J hEx' hj
  · intro q hq
    have hB := hTest q hq
    refine ⟨hB.1,?_⟩
    unfold actualCollisionMarkedTupleBounds
    intro D W K L
    obtain ⟨hKernel,hFinite,hLen⟩ := actual_native_collision_tuple_readback k A v hv M e φ hφ V q n
    let _ : Module.Finite k W := hFinite
    have hCost : K = collisionCost F J s :=
      Finset.sum_congr rfl (fun j _ => congrArg₂ Nat.sub (hH j) (hJ j))
    have hBound : finrank k (ker D) ≤ K := by
      rw [hKernel,hCost]
      exact hB.2
    have hZ : ∑ j ∈ Finset.range s, c j = finrank k W := hSumJ.trans hLen.symm
    exact ⟨hFinite,hLen,hBound,actual_original_collision_equal_kernel_cokernel_defect
      D h c s hSumH hZ hBound⟩

end
end BiranII.NativeOriginalCollisionAllDegree
