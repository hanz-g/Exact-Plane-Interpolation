import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! A selected section over a separated étale map is clopen in its source.
When that source is an actual closed graph preimage, its unwanted branch
has closed image in the chart. This does not identify any selected section
of Paper II with an independently reconstructed point. -/
namespace BiranII.SelectedEtaleSection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
set_option autoImplicit false
universe u

theorem selected_section_isOpenImmersion
    {S W : Scheme.{u}} (p : W ⟶ S) [Etale p] (s : S ⟶ W) (hs : s ≫ p = 𝟙 S) :
    IsOpenImmersion s := by
  have hPost : MorphismProperty.HasOfPostcompProperty @IsOpenImmersion @Etale := by
    apply MorphismProperty.hasOfPostcompProperty_iff_le_diagonal.mpr
    intro X Y g hg
    let _ : Etale g := hg
    exact inferInstanceAs (IsOpenImmersion (pullback.diagonal g))
  have hId : IsOpenImmersion (s ≫ p) := by
    rw [hs]
    infer_instance
  exact hPost.of_postcomp s p (show Etale p from inferInstance) hId

theorem selected_section_range_open_closed
    {S W : Scheme.{u}} (p : W ⟶ S) [Etale p] [IsSeparated p]
    (s : S ⟶ W) (hs : s ≫ p = 𝟙 S) :
    IsOpen (Set.range s) ∧ IsClosed (Set.range s) := by
  let _ : IsOpenImmersion s := selected_section_isOpenImmersion p s hs
  let _ : IsClosedImmersion (s ≫ p) := by
    rw [hs]
    infer_instance
  let _ : IsClosedImmersion s := IsClosedImmersion.of_comp s p
  exact ⟨IsOpenImmersion.isOpen_range s, s.isClosedEmbedding.isClosed_range⟩

theorem unselected_lifts_have_closed_image
    {S W V : Scheme.{u}} (p : W ⟶ S) [Etale p] [IsSeparated p]
    (s : S ⟶ W) (hs : s ≫ p = 𝟙 S) (z : W ⟶ V) [IsClosedImmersion z] :
    IsClosed (z '' (Set.range s)ᶜ) :=
  (IsClosedEmbedding.isClosed_iff_image_isClosed z.isClosedEmbedding).mp
    (selected_section_range_open_closed p s hs).1.isClosed_compl

end BiranII.SelectedEtaleSection
