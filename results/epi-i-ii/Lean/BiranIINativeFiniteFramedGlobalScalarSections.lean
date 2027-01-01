import BiranIINativeFiniteAffineFrameCover
import BiranIINativeAffineFramedScalarSections
import BiranIINativeGroundScalarPullbackTensor
import BiranIINativeFiniteCoverFlatEqualizer
import BiranIINativeGroundOpenCoverEqualizer
/-! Global scalar extension of the same actual cofinally framed native
module on the compact separated original scheme. The finite atlas,
actual pairwise affine intersections, pullback frames and actual
restriction difference all come from the actual geometry. Flatness of
the field extension preserves that literal equalizer. -/
namespace BiranII.NativeFiniteFramedGlobalScalarSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualNativePullbackSections EPI.ActualOpenDualFrame
open BiranII.NativeFiniteAffineFrameCover BiranII.NativeAffineFramedScalarSections
open BiranII.NativeGroundScalarPullbackTensor BiranII.NativeFiniteCoverFlatEqualizer
open BiranII.NativeGroundOpenCoverEqualizer
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u

private theorem pure_restriction
    {k L : Type u} [Field k] [Field L] [Algebra k L]
    {X Y : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of L))]
    (g : Y ⟶ X) (M : X.Modules)
    (C : CommSq g (Y ↘ Spec (CommRingCat.of L)) (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    {U V : X.Opens} (i : V ⟶ U) :
    let _ : Module k Γ(M,U) := sectionsBaseModule k M U
    let _ : Module k Γ(M,V) := sectionsBaseModule k M V
    let _ : Module L Γ((Scheme.Modules.pullback g).obj M,g ⁻¹ᵁ U) :=
      sectionsBaseModule L ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ U)
    let _ : Module L Γ((Scheme.Modules.pullback g).obj M,g ⁻¹ᵁ V) :=
      sectionsBaseModule L ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ V)
    ∀ (EU : L ⊗[k] Γ(M,U) ≃ₗ[L] Γ((Scheme.Modules.pullback g).obj M,g ⁻¹ᵁ U))
      (EV : L ⊗[k] Γ(M,V) ≃ₗ[L] Γ((Scheme.Modules.pullback g).obj M,g ⁻¹ᵁ V)),
      (∀ (a : L) (s : Γ(M,U)), EU (a ⊗ₜ[k] s) = a • actualNativePullSection g M U s) →
      (∀ (a : L) (s : Γ(M,V)), EV (a ⊗ₜ[k] s) = a • actualNativePullSection g M V s) →
      ∀ (a : L) (s : Γ(M,U)),
      ((Scheme.Modules.pullback g).obj M).presheaf.map ((Opens.map g.base).map i).op (EU (a ⊗ₜ[k] s)) =
        EV (a ⊗ₜ[k] M.presheaf.map i.op s) := by
  intro modKU modKV modLU modLV EU EV hU hV a s
  let z := M.presheaf.map i.op s
  have h₁ : EU (a ⊗ₜ[k] s) = nativeGroundScalarPullbackTensorMap g M C U (a ⊗ₜ[k] s) :=
    (hU a s).trans (actual_native_ground_scalar_pullback_tensor_tmul g M C U a s).symm
  have h₂ : nativeGroundScalarPullbackTensorMap g M C V (a ⊗ₜ[k] z) = EV (a ⊗ₜ[k] z) :=
    (actual_native_ground_scalar_pullback_tensor_tmul g M C V a z).trans (hV a z).symm
  exact (congrArg (((Scheme.Modules.pullback g).obj M).presheaf.map ((Opens.map g.base).map i).op).hom h₁).trans
    ((actual_native_ground_scalar_pullback_tensor_pure_restrict g M C i a s).trans h₂)

theorem actual_native_finite_framed_global_scalar_sections
    {k L : Type u} [Field k] [Field L] [Algebra k L]
    {X Y : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of L))]
    [CompactSpace X] [IsSeparated (X ↘ Spec (CommRingCat.of k))]
    (g : Y ⟶ X) (M : X.Modules) (hM : HasNativeCofinalFrames M)
    (H : IsPullback g (Y ↘ Spec (CommRingCat.of L)) (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k L)))) :
    ∃ E : L ⊗[k] Γ(M,⊤) ≃ₗ[L] Γ((Scheme.Modules.pullback g).obj M,⊤),
      ∀ (a : L) (s : Γ(M,⊤)), E (a ⊗ₜ[k] s) =
        a • (show Γ((Scheme.Modules.pullback g).obj M,⊤) from actualNativePullSection g M ⊤ s) := by
  classical
  obtain ⟨t,U,hCov,hFrame,hOverlap⟩ := actual_native_finite_affine_frame_cover k M hM
  let W : t → Y.Opens := fun i => g ⁻¹ᵁ U i
  let N := (Scheme.Modules.pullback g).obj M
  let _ : ∀ i : t, Module k Γ(M,U i) := fun i => sectionsBaseModule k M (U i)
  let _ : ∀ ij : t × t, Module k Γ(M,U ij.1 ⊓ U ij.2) :=
    fun ij => sectionsBaseModule k M (U ij.1 ⊓ U ij.2)
  let _ : ∀ i : t, Module L Γ(N,W i) := fun i => sectionsBaseModule L N (W i)
  let _ : ∀ ij : t × t, Module L Γ(N,W ij.1 ⊓ W ij.2) :=
    fun ij => sectionsBaseModule L N (W ij.1 ⊓ W ij.2)
  have hCovY : (⊤ : Y.Opens) ≤ ⨆ i, W i := by
    change (⊤ : Y.Opens) ≤ ⨆ i, g ⁻¹ᵁ U i
    rw [← Scheme.Hom.preimage_iSup,← g.preimage_top]
    exact (Opens.map g.base).monotone hCov
  have hLoc (i : t) : ∃ E : L ⊗[k] Γ(M,U i) ≃ₗ[L] Γ(N,W i),
      ∀ (a : L) (s : Γ(M,U i)), E (a ⊗ₜ[k] s) = a • actualNativePullSection g M (U i) s :=
    actual_native_affine_framed_scalar_sections g M (U i) (hFrame i).1 H
      (Classical.choice (hFrame i).2)
  have hPair (ij : t × t) : ∃ E : L ⊗[k] Γ(M,U ij.1 ⊓ U ij.2) ≃ₗ[L] Γ(N,W ij.1 ⊓ W ij.2),
      ∀ (a : L) (s : Γ(M,U ij.1 ⊓ U ij.2)), E (a ⊗ₜ[k] s) =
        a • (show Γ(N,W ij.1 ⊓ W ij.2) from
          actualNativePullSection g M (U ij.1 ⊓ U ij.2) s) :=
    actual_native_affine_framed_scalar_sections g M (U ij.1 ⊓ U ij.2)
      (hOverlap ij.1 ij.2).1 H (Classical.choice (hOverlap ij.1 ij.2).2)
  choose eV heV using hLoc
  choose eW heW using hPair
  let d := nativeGroundCoverDifference k M U
  let d' := nativeGroundCoverDifference L N W
  have hSq (a : L) (v : ∀ i : t, Γ(M,U i)) :
      d' (fun i => eV i (a ⊗ₜ[k] v i)) = fun ij => eW ij (a ⊗ₜ[k] d v ij) := by
    funext ij
    let i := ij.1
    let j := ij.2
    let u : U i ⊓ U j ⟶ U i := homOfLE inf_le_left
    let w : U i ⊓ U j ⟶ U j := homOfLE inf_le_right
    let u' : W i ⊓ W j ⟶ W i := homOfLE inf_le_left
    let w' : W i ⊓ W j ⟶ W j := homOfLE inf_le_right
    have hu : u' = (Opens.map g.base).map u := Subsingleton.elim _ _
    have hw : w' = (Opens.map g.base).map w := Subsingleton.elim _ _
    have hl : N.presheaf.map u'.op (eV i (a ⊗ₜ[k] v i)) =
        eW (i,j) (a ⊗ₜ[k] M.presheaf.map u.op (v i)) := by
      rw [hu]
      exact pure_restriction g M H.toCommSq u (eV i) (eW (i,j)) (heV i) (heW (i,j)) a (v i)
    have hr : N.presheaf.map w'.op (eV j (a ⊗ₜ[k] v j)) =
        eW (i,j) (a ⊗ₜ[k] M.presheaf.map w.op (v j)) := by
      rw [hw]
      exact pure_restriction g M H.toCommSq w (eV j) (eW (i,j)) (heV j) (heW (i,j)) a (v j)
    change N.presheaf.map u'.op (eV i (a ⊗ₜ[k] v i)) -
        N.presheaf.map w'.op (eV j (a ⊗ₜ[k] v j)) =
      eW (i,j) (a ⊗ₜ[k] (M.presheaf.map u.op (v i) - M.presheaf.map w.op (v j)))
    rw [hl,hr,TensorProduct.tmul_sub,map_sub]
  obtain ⟨e₀,h₀⟩ := actual_native_ground_cover_global_sections k M U hCov
  obtain ⟨e₁,h₁⟩ := actual_native_ground_cover_global_sections L N W hCovY
  obtain ⟨eK,hK⟩ := actual_native_finite_cover_flat_equalizer k L
    (fun i : t => Γ(M,U i)) (fun ij : t × t => Γ(M,U ij.1 ⊓ U ij.2))
    (fun i : t => Γ(N,W i)) (fun ij : t × t => Γ(N,W ij.1 ⊓ W ij.2))
    d d' eV eW hSq
  let E : L ⊗[k] Γ(M,⊤) ≃ₗ[L] Γ(N,⊤) :=
    ((e₀.baseChange k L Γ(M,⊤) (LinearMap.ker d)).trans eK).trans e₁.symm
  refine ⟨E,?_⟩
  intro a s
  let pulled : Γ(N,⊤) := actualNativePullSection g M ⊤ s
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of Y) := ⟨N.presheaf,N.isSheaf⟩
  apply F.eq_of_locally_eq' W ⊤ (fun i => (W i).leTop) hCovY
  intro i
  have hRead : (e₁ (E (a ⊗ₜ[k] s))).val i =
      eV i (a ⊗ₜ[k] M.presheaf.map (U i).leTop.op s) := by
    change (e₁ (e₁.symm (eK ((e₀.baseChange k L Γ(M,⊤) (LinearMap.ker d)) (a ⊗ₜ[k] s))))).val i = _
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.baseChange_tmul,hK,h₀]
  have hActual : N.presheaf.map (W i).leTop.op (a • pulled) =
      a • actualNativePullSection g M (U i) (M.presheaf.map (U i).leTop.op s) := by
    rw [base_smul_globalSections_eq_baseRingToStructurePresheaf_smul L Y N]
    change N.presheaf.map (W i).leTop.op
      ((Y.baseRingToStructurePresheaf L).app (op ⊤) a • pulled) =
      (Y.baseRingToStructurePresheaf L).app (op (W i)) a •
        actualNativePullSection g M (U i) (M.presheaf.map (U i).leTop.op s)
    rw [presheaf_map_baseRingToStructurePresheaf_smul]
    have hArrow : (W i).leTop = ((Opens.map g.base).map (U i).leTop) := Subsingleton.elim _ _
    rw [hArrow,actualNativePullSection_restrict]
    rfl
  exact (h₁ (E (a ⊗ₜ[k] s)) i).symm.trans (hRead.trans
    ((heV i a (M.presheaf.map (U i).leTop.op s)).trans hActual.symm))

end
end BiranII.NativeFiniteFramedGlobalScalarSections
