import BiranIIOriginalNativeMarkedTaylorEvaluation
import BiranIINativeTaylorMatrixRankLower
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base

/-! The original weighted interpolation line on the actual field
Cartesian surface has the paper's elementary lower bound. The
same labelled native Taylor evaluation computes its kernel, with
the literal ideal tensor, and the stronger H⁰ lower bound yields
the actual alternating cohomology expression under H²(D₀)=0.
No Riemann--Roch or new cohomology equality is assumed. -/
namespace BiranII.OriginalNativeMarkedTaylorIdealLower
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open EPI.ActualAffineOpenSpecRingRead EPI.ActualNativeFrameTransport
open BiranII.OriginalNativeMarkedTaylorEvaluation BiranII.NativeTaylorMatrixRankLower
open BiranII.NativeUniversalTaylorJetMatrix BiranII.NativeAffineMarkParameterRing
open BiranII.NativeWeightedLineKernel
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
theorem actual_original_native_marked_taylor_ideal_lower
    {k F : Type u} [Field k] [Field F] [Algebra k F]
    {X Y : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of F))]
    [CompactSpace X] [IsSeparated (X ↘ Spec (CommRingCat.of k))]
    (g : Y ⟶ X) (H : IsPullback g (Y ↘ Spec (CommRingCat.of F)) (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k F))))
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
    (m : ι → (Spec (CommRingCat.of F) ⟶ Y)) [∀ i, IsClosedImmersion (m i)]
    (hm : ∀ i, m i ≫ (Y ↘ Spec (CommRingCat.of F)) = 𝟙 _)
    (q : ∀ i, A i →ₐ[k] F)
    (hMark : ∀ i, m i ≫ g = Spec.map (CommRingCat.ofHom (q i).toRingHom) ≫ v i)
    (w : ι → ℕ)
    (hd : Pairwise (fun i j => Disjoint (((m i).ker).support : Set ↥Y)
      (((m j).ker).support : Set ↥Y))) :
    let Q := (Scheme.Modules.pullback g).obj D₀
    let K : Y.IdealSheafData := ∏ a ∈ (Finset.univ : Finset ι), ((m a).ker) ^ w a
    let T := nativeGroundWeightedTupleEval F (Finset.univ : Finset ι)
      (fun i => (m i).ker) w Q
    let L := siteTensor Q K.sheaf
    Module.finrank F Γ(L,⊤) = Module.finrank F (LinearMap.ker T) ∧
    max ((Module.finrank k Γ(D₀,⊤) : ℤ) - (jetLength w : ℤ)) 0 ≤
      (Module.finrank F Γ(L,⊤) : ℤ) ∧
    (Subsingleton (Cohomology D₀ 2) →
      max ((Module.finrank k (Cohomology D₀ 0) : ℤ) -
        (Module.finrank k (Cohomology D₀ 1) : ℤ) +
        (Module.finrank k (Cohomology D₀ 2) : ℤ) - (jetLength w : ℤ)) 0 ≤
        (Module.finrank F Γ(L,⊤) : ℤ)) := by
  classical
  intro Q K T L
  let U (i : ι) := (v i).opensRange
  let ht (i : ι) : (⊤ : (Spec (CommRingCat.of (A i))).Opens) ≤ (v i) ⁻¹ᵁ U i := by
    intro z _
    exact (Scheme.Hom.mem_preimage (v i)).mpr (Scheme.Hom.mem_opensRange.mpr ⟨z,rfl⟩)
  let eA (i : ι) := actualAffineOpenSpecRead (v i) (U i) rfl (ht i)
  let f (i : ι) (j : J) : A i := eA i (c₀ i j)
  let M := (universalTaylorJetMatrix A φ hφ w f).map (parameterPoint A q).toRingHom
  obtain ⟨E⟩ : Nonempty (LinearMap.ker M.mulVecLin ≃ₗ[F] LinearMap.ker T) :=
    actual_original_native_marked_taylor_evaluation g H D₀ hD₀ b A v hv φ hφ hφK
      e c₀ hFrame m hm q hMark w
  have hLow : max ((Fintype.card J : ℤ) - (jetLength w : ℤ)) 0 ≤
      (Module.finrank F (LinearMap.ker M.mulVecLin) : ℤ) :=
    (actual_native_specialized_taylor_rank_lower A φ hφ w f q).2
  have hQ : HasNativeCofinalFrames Q := pullback_hasNativeCofinalFrames g D₀ hD₀
  obtain ⟨eL,_⟩ := actual_native_finite_weighted_line_kernel F (Finset.univ : Finset ι)
    (fun i => (m i).ker) w K rfl hd Q hQ
  have hL : Module.finrank F Γ(L,⊤) = Module.finrank F (LinearMap.ker T) :=
    eL.finrank_eq
  have hc : Module.finrank k Γ(D₀,⊤) = Fintype.card J :=
    Module.finrank_eq_card_basis b
  have hl : max ((Module.finrank k Γ(D₀,⊤) : ℤ) - (jetLength w : ℤ)) 0 ≤
      (Module.finrank F Γ(L,⊤) : ℤ) := by
    rw [hc,hL,← E.finrank_eq]
    exact hLow
  refine ⟨hL,hl,?_⟩
  intro h₂
  let _ : Subsingleton (Cohomology D₀ 2) := h₂
  have h0 : Module.finrank k (Cohomology D₀ 0) = Module.finrank k Γ(D₀,⊤) :=
    (cohomologyZeroBaseLinearEquiv k X D₀).finrank_eq
  have h2 : Module.finrank k (Cohomology D₀ 2) = 0 :=
    Module.finrank_eq_zero_of_subsingleton k (Cohomology D₀ 2)
  rw [h0,h2]
  omega

end
end BiranII.OriginalNativeMarkedTaylorIdealLower
