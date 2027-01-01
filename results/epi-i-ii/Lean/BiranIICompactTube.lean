import BiranIICompactSphere
import Mathlib.Topology.Separation.Regular

/-! Uniform chordal enlargement inside the open cone, measured on the
    whole unit sphere and intersected with the nonnegative chart by membership. -/
namespace BiranII
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem compact_tube {S X : Set (ι → ℝ)} (hs : IsCompact S)
    (hx : sphereOpen X) (he : S ⊆ X) :
    ∃ Y : Set (ι → ℝ), IsCompact Y ∧ Y ⊆ X ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, holdsTube Y δ x := by
  obtain ⟨_,U,hu,rfl⟩ := hx
  have hsu : S ⊆ U := fun _ hp => (he hp).2
  obtain ⟨V,hv,hsv,hvu⟩ := hs.exists_isOpen_closure_subset (hu.mem_nhdsSet.mpr hsu)
  let Y := fullSphere ι ∩ closure V
  refine ⟨Y,compact_sphere.inter_right isClosed_closure,
    fun _ hy => ⟨hy.1,hvu hy.2⟩,?_⟩
  have hc := hs.prod (compact_sphere.diff hv)
  let f : (ι → ℝ) × (ι → ℝ) → ℝ := fun z => radius (z.1-z.2)
  have hf : Continuous f := continuous_radius.comp (continuous_fst.sub continuous_snd)
  have hp : ∀ z ∈ S ×ˢ (fullSphere ι \ V), 0 < f z := by
    intro z hz
    apply chord_positive
    intro e
    exact hz.2.2 (e ▸ hsv hz.1)
  obtain ⟨a,ha,hg⟩ := hc.exists_forall_le' hf.continuousOn hp
  refine ⟨a/2,half_pos ha,?_⟩
  intro x hx y hy hd
  refine ⟨hy.2,subset_closure ?_⟩
  by_contra h
  have q : a ≤ radius (x-y) := hg (x,y) ⟨hx,hy.2,h⟩
  exact (half_lt_self ha).not_ge (q.trans hd)

end
end BiranII
