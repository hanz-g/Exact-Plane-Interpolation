import BiranIIOriginalNativeMarkedTaylorEvaluation
import Mathlib.LinearAlgebra.Matrix.Rank
/-! Promote the actual one-family formal-field weighted-section bound
to a nonempty principal rank-open on the original ordered chart
parameter space. All subsequent evaluations remain the actual
native weighted closed sections on genuine field Cartesian fibres.
Density of this open in the complete original parameter space is
a separate geometric assertion. -/
namespace BiranII.OriginalNativeMarkedTaylorRankOpen
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open EPI.ActualAffineOpenSpecRingRead
open BiranII.OriginalNativeMarkedTaylorEvaluation
open BiranII.NativeUniversalTaylorJetMatrix BiranII.NativeAffineMarkParameterRing
open BiranII.NativeWeightedLineKernel
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
theorem actual_original_native_marked_taylor_rank_open
    {k F₀ : Type u} [Field k] [Field F₀] [Algebra k F₀]
    {X Y₀ : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))] [Y₀.Over (Spec (CommRingCat.of F₀))]
    [CompactSpace X] [IsSeparated (X ↘ Spec (CommRingCat.of k))]
    (g₀ : Y₀ ⟶ X) (H₀ : IsPullback g₀ (Y₀ ↘ Spec (CommRingCat.of F₀)) (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k F₀))))
    (D₀ : X.Modules) (hD₀ : HasNativeCofinalFrames D₀)
    {ι J : Type u} [Fintype ι] [DecidableEq ι] [Fintype J]
    (b : Module.Basis J k Γ(D₀,⊤))
    (A : ι → CommAlgCat.{u} k)
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ X) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ (X ↘ Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (φ : ∀ i, MvPolynomial (Fin 2) k →+* A i) (hφ : ∀ i, (φ i).Etale)
    (hφK : ∀ i c, φ i (MvPolynomial.C c) = algebraMap k (A i) c)
    (e : ∀ i, SheafOfModules.unit (v i).opensRange.toScheme.ringCatSheaf ≅
      D₀.restrict (v i).opensRange.ι)
    (c₀ : ∀ i, J → Γ(X,(v i).opensRange))
    (hFrame : ∀ i j, c₀ i j • EPI.ActualOpenModuleFrame.ambientCompatibleFrameSection D₀ (v i).opensRange (e i) =
      D₀.presheaf.map (v i).opensRange.leTop.op (b j))
    (m₀ : ι → (Spec (CommRingCat.of F₀) ⟶ Y₀)) [∀ i, IsClosedImmersion (m₀ i)]
    (hm₀ : ∀ i, m₀ i ≫ (Y₀ ↘ Spec (CommRingCat.of F₀)) = 𝟙 _)
    (q₀ : ∀ i, A i →ₐ[k] F₀)
    (hMark₀ : ∀ i, m₀ i ≫ g₀ = Spec.map (CommRingCat.ofHom (q₀ i).toRingHom) ≫ v i)
    (w : ι → ℕ) (bd : ℕ)
    (hBound : Module.finrank F₀ (LinearMap.ker (nativeGroundWeightedTupleEval F₀
      (Finset.univ : Finset ι) (fun i => (m₀ i).ker) w ((Scheme.Modules.pullback g₀).obj D₀))) ≤ bd) :
    ∃ δ : parameterRing A, parameterPoint A q₀ δ ≠ 0 ∧
      ∀ (F : Type u) [Field F] [Algebra k F] {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of F))]
        (g : Y ⟶ X) (_H : IsPullback g (Y ↘ Spec (CommRingCat.of F)) (X ↘ Spec (CommRingCat.of k))
          (Spec.map (CommRingCat.ofHom (algebraMap k F))))
        (m : ι → (Spec (CommRingCat.of F) ⟶ Y)) [∀ i, IsClosedImmersion (m i)]
        (_hm : ∀ i, m i ≫ (Y ↘ Spec (CommRingCat.of F)) = 𝟙 _)
        (q : ∀ i, A i →ₐ[k] F)
        (_hMark : ∀ i, m i ≫ g = Spec.map (CommRingCat.ofHom (q i).toRingHom) ≫ v i),
        parameterPoint A q δ ≠ 0 →
        Module.finrank F (LinearMap.ker (nativeGroundWeightedTupleEval F
          (Finset.univ : Finset ι) (fun i => (m i).ker) w ((Scheme.Modules.pullback g).obj D₀))) ≤ bd := by
  classical
  let U (i : ι) := (v i).opensRange
  let ht (i : ι) : (⊤ : (Spec (CommRingCat.of (A i))).Opens) ≤ (v i) ⁻¹ᵁ U i := by
    intro z _
    exact (Scheme.Hom.mem_preimage (v i)).mpr (Scheme.Hom.mem_opensRange.mpr ⟨z,rfl⟩)
  let eA (i : ι) := actualAffineOpenSpecRead (v i) (U i) rfl (ht i)
  let f (i : ι) (j : J) : A i := eA i (c₀ i j)
  let M := universalTaylorJetMatrix A φ hφ w f
  have hSum (F : Type u) [Field F] [Algebra k F] {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of F))]
      (g : Y ⟶ X) (H : IsPullback g (Y ↘ Spec (CommRingCat.of F)) (X ↘ Spec (CommRingCat.of k))
        (Spec.map (CommRingCat.ofHom (algebraMap k F))))
      (m : ι → (Spec (CommRingCat.of F) ⟶ Y)) [∀ i, IsClosedImmersion (m i)]
      (hm : ∀ i, m i ≫ (Y ↘ Spec (CommRingCat.of F)) = 𝟙 _)
      (q : ∀ i, A i →ₐ[k] F)
      (hMark : ∀ i, m i ≫ g = Spec.map (CommRingCat.ofHom (q i).toRingHom) ≫ v i) :
      (M.map (parameterPoint A q).toRingHom).rank +
        Module.finrank F (LinearMap.ker (nativeGroundWeightedTupleEval F
          (Finset.univ : Finset ι) (fun i => (m i).ker) w ((Scheme.Modules.pullback g).obj D₀))) = Fintype.card J := by
    let M' := M.map (parameterPoint A q).toRingHom
    let T := nativeGroundWeightedTupleEval F (Finset.univ : Finset ι)
      (fun i => (m i).ker) w ((Scheme.Modules.pullback g).obj D₀)
    obtain ⟨E⟩ : Nonempty (LinearMap.ker M'.mulVecLin ≃ₗ[F] LinearMap.ker T) :=
      actual_original_native_marked_taylor_evaluation g H D₀ hD₀ b A v hv φ hφ hφK e c₀ hFrame m hm q hMark w
    have hs := LinearMap.finrank_range_add_finrank_ker M'.mulVecLin
    rw [Matrix.finrank_range_mulVecLin,E.finrank_eq,Module.finrank_fintype_fun_eq_card] at hs
    exact hs
  have hWitness := hSum F₀ g₀ H₀ m₀ hm₀ q₀ hMark₀
  have hRank : Fintype.card J - bd ≤ (M.map (parameterPoint A q₀).toRingHom).rank := by omega
  obtain ⟨δ,hδ,hOpen⟩ := actual_witness_universalTaylorJetMatrix_minor A φ hφ w f q₀ (Fintype.card J-bd) hRank
  refine ⟨δ,hδ,?_⟩
  intro F _ _ Y _ g H m _ hm q hMark hq
  have hR : Fintype.card J - bd ≤ (M.map (parameterPoint A q).toRingHom).rank := hOpen F q hq
  have hS := hSum F g H m hm q hMark
  omega
end
end BiranII.OriginalNativeMarkedTaylorRankOpen
