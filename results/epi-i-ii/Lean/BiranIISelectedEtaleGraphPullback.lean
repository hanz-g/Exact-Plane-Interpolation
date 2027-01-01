import BiranIISelectedEtaleSection
import Mathlib.AlgebraicGeometry.Restrict

/-! A specified lift of a marked graph through an actual separated étale
chart becomes the whole graph preimage after removing its unselected
closed branch. This proves a scheme pullback, not just equal supports. -/
namespace BiranII.SelectedEtaleGraphPullback
open AlgebraicGeometry BiranII.SelectedEtaleSection CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
universe u

variable {S V M : Scheme.{u}} (f : V ⟶ M) (γ : S ⟶ M)
variable (s : S ⟶ V) (hs : s ≫ f = γ)

def selectedGraphLift : S ⟶ pullback f γ :=
  pullback.lift s (𝟙 S) (hs.trans (Category.id_comp γ).symm)

theorem selectedGraphLift_to_chart :
    selectedGraphLift f γ s hs ≫ pullback.fst f γ = s :=
  pullback.lift_fst _ _ _

theorem selectedGraphLift_to_base :
    selectedGraphLift f γ s hs ≫ pullback.snd f γ = 𝟙 S :=
  pullback.lift_snd _ _ _

variable [Etale f]

local instance selectedGraphLift_openImmersion :
    IsOpenImmersion (selectedGraphLift f γ s hs) :=
  selected_section_isOpenImmersion (pullback.snd f γ) (selectedGraphLift f γ s hs)
    (selectedGraphLift_to_base f γ s hs)

variable [IsSeparated f] [IsClosedImmersion γ]

def selectedGraphOpen : V.Opens :=
  ⟨(pullback.fst f γ '' (Set.range (selectedGraphLift f γ s hs))ᶜ)ᶜ,
    (unselected_lifts_have_closed_image (pullback.snd f γ) (selectedGraphLift f γ s hs)
      (selectedGraphLift_to_base f γ s hs) (pullback.fst f γ)).isOpen_compl⟩

private theorem selected_section_range_sub_open :
    Set.range s ⊆ Set.range (selectedGraphOpen f γ s hs).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x, rfl⟩
  let z := pullback.fst f γ
  let l := selectedGraphLift f γ s hs
  change s x ∉ z '' (Set.range l)ᶜ
  rintro ⟨w, hw, he⟩
  have hx : z (l x) = s x :=
    congrArg (fun a : S ⟶ V => a x) (selectedGraphLift_to_chart f γ s hs)
  exact hw ⟨x, z.isClosedEmbedding.injective (hx.trans he.symm)⟩

def selectedSectionToGraphOpen : S ⟶ (selectedGraphOpen f γ s hs) :=
  IsOpenImmersion.lift (selectedGraphOpen f γ s hs).ι s (selected_section_range_sub_open f γ s hs)

theorem selected_section_to_open_comp_inclusion :
    selectedSectionToGraphOpen f γ s hs ≫ (selectedGraphOpen f γ s hs).ι = s :=
  IsOpenImmersion.lift_fac _ _ _

private theorem selectedGraphOpen_preimage :
    (pullback.fst f γ) ⁻¹ᵁ (selectedGraphOpen f γ s hs) =
      (selectedGraphLift f γ s hs).opensRange := by
  classical
  let z := pullback.fst f γ
  let l := selectedGraphLift f γ s hs
  change z ⁻¹ᵁ (selectedGraphOpen f γ s hs) = l.opensRange
  ext w
  change (z w ∉ z '' (Set.range l)ᶜ) ↔ w ∈ Set.range l
  constructor
  · intro h
    by_contra hn
    exact h ⟨w, hn, rfl⟩
  · rintro ⟨x, rfl⟩ ⟨v, hv, he⟩
    exact hv ⟨x, z.isClosedEmbedding.injective he.symm⟩

theorem selected_graph_actual_pullback :
    IsPullback (selectedSectionToGraphOpen f γ s hs) (𝟙 S)
      ((selectedGraphOpen f γ s hs).ι ≫ f) γ := by
  let z := pullback.fst f γ
  let p := pullback.snd f γ
  let l := selectedGraphLift f γ s hs
  let U := selectedGraphOpen f γ s hs
  let sl := selectedSectionToGraphOpen f γ s hs
  have hc : l ≫ z = sl ≫ U.ι :=
    (selectedGraphLift_to_chart f γ s hs).trans
      (selected_section_to_open_comp_inclusion f γ s hs).symm
  have hpre : z ⁻¹ᵁ U.ι.opensRange = l.opensRange := by
    rw [Scheme.Opens.opensRange_ι]
    exact selectedGraphOpen_preimage f γ s hs
  have htop : IsPullback sl l U.ι z := IsOpenImmersion.isPullback sl l U.ι z hc hpre
  have hb : IsPullback z p f γ := IsPullback.of_hasPullback f γ
  have hf : IsPullback sl (l ≫ p) (U.ι ≫ f) γ := htop.paste_vert hb
  change IsPullback sl (𝟙 S) (U.ι ≫ f) γ
  rw [← selectedGraphLift_to_base f γ s hs]
  exact hf

end
end BiranII.SelectedEtaleGraphPullback
