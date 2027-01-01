import EPIPaperISexticOriginalCobleDVRFirstGammaAxisAffine

/-! Actual first-family intersections can be refined near a point of
the same original Γ while forcing the entire reduced centre of the
refinement into a specified Γ open. No replacement first affine or
coefficient-ring localization is introduced. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev i := originalCobleDVRSecondCenterInclusion K v

theorem originalCobleDVRSecondGamma_common_first_affine_refinement
    (U₀ U₁ : (Y K v).affineOpens) (B : (G K).Opens) (x : G K)
    (hx : x∈B) (h₀ : i K v x∈U₀.val) (h₁ : i K v x∈U₁.val) :
    ∃ U : (Y K v).affineOpens, U≤U₀ ∧ U≤U₁ ∧ i K v x∈U.val ∧
      (i K v)⁻¹ᵁ U.val≤B := by
  let f := i K v
  let _ : IsClosedImmersion f := originalCobleDVRSecondCenter_isClosedImmersion K v
  let D : Set (Y K v) := f '' (B : Set (G K))ᶜ
  have hd : IsClosed D := (Scheme.Hom.isClosedEmbedding f).isClosedMap _ B.isOpen.isClosed_compl
  let W₀ : (Y K v).Opens := ⟨Dᶜ,hd.isOpen_compl⟩
  let W : (Y K v).Opens := U₀.val ⊓ U₁.val ⊓ W₀
  have hz : f x∈W₀ := by
    change f x∉D
    rintro ⟨z,hz,he⟩
    exact hz (((Scheme.Hom.isClosedEmbedding f).injective he).symm ▸ hx)
  have hw : f x∈W := ⟨⟨h₀,h₁⟩,hz⟩
  obtain ⟨_,⟨A,hA,rfl⟩,hxA,hsub⟩ :=
    (Y K v).isBasis_affineOpens.exists_subset_of_mem_open hw W.isOpen
  let U : (Y K v).affineOpens := ⟨A,hA⟩
  have hW : A≤W := hsub
  refine ⟨U,hW.trans (inf_le_left.trans inf_le_left),
    hW.trans (inf_le_left.trans inf_le_right),hxA,?_⟩
  intro z hz
  by_contra hnot
  have hzA : f z∈A := (Scheme.Hom.mem_preimage f).mp hz
  have hzW : f z∈W₀ := (hW.trans inf_le_right) hzA
  change f z∉D at hzW
  exact hzW ⟨z,hnot,rfl⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
