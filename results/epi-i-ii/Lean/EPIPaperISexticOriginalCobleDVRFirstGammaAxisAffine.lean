import EPIPaperISexticOriginalCobleOriginalGammaCoframeAxisPuncture
import EPIPaperISexticOriginalCobleDVRSecondCenter

/-! A genuine neighbourhood in the original first family can be made
small simultaneously on its actual old fibre and on its actual centre.
This is the pointwise affine refinement needed for the two binary axes,
not a new family or a formal choice of an abstract centre. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev X := OriginalCobleGluedOldArm K
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev j := originalCobleDVROldToFirst K v
private abbrev i := originalCobleDVRSecondCenterInclusion K v
private abbrev p := originalCobleDVRFirstProjection K v
private abbrev g := originalCobleActualStrictTransformInclusion K

theorem originalCobleDVRFirst_common_affine_near_actual_Gamma_axis
    (x : G K) (B : (G K).Opens) (V : (originalCobleDVRPlane K).Opens)
    (hx : x ∈ B) (hxV : (i K v) x ∈ (p K v) ⁻¹ᵁ V)
    (hxP : (g K) x ∈ originalCobleOldDensePuncture K) :
    ∃ U : (Y K v).affineOpens, (i K v) x ∈ U.val ∧
      U.val ≤ (p K v) ⁻¹ᵁ V ∧
      (j K v) ⁻¹ᵁ U.val ≤ originalCobleOldDensePuncture K ∧
      (i K v) ⁻¹ᵁ U.val ≤ B := by
  let f := i K v
  let h := j K v
  let O := originalCobleOldDensePuncture K
  let _ : IsClosedImmersion f := originalCobleDVRSecondCenter_isClosedImmersion K v
  let _ : IsClosedImmersion h := originalCobleDVROldToFirst_isClosedImmersion K v
  let D₀ : Set (Y K v) := f '' (B : Set (G K))ᶜ
  let D₁ : Set (Y K v) := h '' (O : Set (X K))ᶜ
  have hd₀ : IsClosed D₀ := (Scheme.Hom.isClosedEmbedding f).isClosedMap _ B.isOpen.isClosed_compl
  have hd₁ : IsClosed D₁ := (Scheme.Hom.isClosedEmbedding h).isClosedMap _ O.isOpen.isClosed_compl
  let W₀ : (Y K v).Opens := ⟨D₀ᶜ,hd₀.isOpen_compl⟩
  let W₁ : (Y K v).Opens := ⟨D₁ᶜ,hd₁.isOpen_compl⟩
  let W : (Y K v).Opens := ((p K v) ⁻¹ᵁ V) ⊓ W₀ ⊓ W₁
  have h₀ : f x ∈ W₀ := by
    change f x ∉ D₀
    rintro ⟨z,hz,he⟩
    exact hz (((Scheme.Hom.isClosedEmbedding f).injective he).symm ▸ hx)
  have heq : f x = h ((g K) x) := Scheme.Hom.comp_apply (g K) h x
  have h₁ : f x ∈ W₁ := by
    change f x ∉ D₁
    rintro ⟨z,hz,he⟩
    exact hz (((Scheme.Hom.isClosedEmbedding h).injective (he.trans heq)).symm ▸ hxP)
  have hw : f x ∈ W := ⟨⟨hxV,h₀⟩,h₁⟩
  obtain ⟨_,⟨U,hU,rfl⟩,hxU,hle⟩ :=
    (Y K v).isBasis_affineOpens.exists_subset_of_mem_open hw W.isOpen
  have hsub : U ≤ W := hle
  refine ⟨⟨U,hU⟩,hxU,hsub.trans (inf_le_left.trans inf_le_left),?_,?_⟩
  · intro z hz
    by_contra hn
    have hZ : h z ∈ U := (Scheme.Hom.mem_preimage h).mp hz
    have hNo : h z ∉ D₁ := ((hsub hZ).2 : h z ∈ W₁)
    exact hNo ⟨z,hn,rfl⟩
  · intro z hz
    by_contra hn
    have hZ : f z ∈ U := (Scheme.Hom.mem_preimage f).mp hz
    have hNo : f z ∉ D₀ := ((hsub hZ).1.2 : f z ∈ W₀)
    exact hNo ⟨z,hn,rfl⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
