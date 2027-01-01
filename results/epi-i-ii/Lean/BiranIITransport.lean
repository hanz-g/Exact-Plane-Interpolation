import BiranIIGluedImage
import BiranIICompactTube
import BiranIIProjectedThreshold

/-! Compact-uniform exactness in the fused open cone of Paper II, Theorem B. The preceding
numerical threshold depends on the two input bounds. -/
namespace BiranII
noncomputable section
variable {K α ι : Type*} [Field K] [Fintype α] [Fintype ι]

def asymptoticCone (K : Type*) [Field K] (X : Set (ι → ℝ)) : Prop :=
  sphereOpen X ∧ ∀ S, IsCompact S → S ⊆ X → ∃ M, exactThroughout K S M

variable [CharZero K] [Nonempty ι]
  {X : Set (α ⊕ Unit → ℝ)} {Y : Set (ι → ℝ)}

theorem transported_compact (hx : asymptoticCone K X) (hy : asymptoticCone K Y)
    {Z : Set (α ⊕ ι → ℝ)} (hz : IsCompact Z) (he : Z ⊆ gluedCone X Y) :
    ∃ A : Set (α ⊕ Unit → ℝ), IsCompact A ∧ A ⊆ X ∧
    ∃ Mr Ms a δ : ℝ, 0 < a ∧ 0 < δ ∧
      exactThroughout K A Mr ∧ exactThroughout K (peelBlock '' Z) Ms ∧
      (∀ z ∈ Z, a ≤ collapse z (.inr ())) ∧
      (∀ z ∈ Z, holdsTube A δ (collapse z)) ∧
      exactThroughout K Z (incomingThreshold ι Mr Ms a δ) := by
  have hX : collapse '' Z ⊆ X :=
    Set.image_subset_iff.mpr fun {_} h => (he h).2.1
  have hY : peelBlock '' Z ⊆ Y :=
    Set.image_subset_iff.mpr fun {_} h => (he h).2.2
  have hW := hz.image continuous_collapse
  have hB := hz.image_of_continuousOn
    (continuous_peel.mono (fun {_} h => (he h).1.1))
  obtain ⟨a,ha,hw⟩ := hW.exists_forall_le' (continuous_apply (Sum.inr ())).continuousOn
    (fun _ h => (hx.1.1 (hX h)).1 _)
  obtain ⟨A,hA,hAX,δ,hδ,hg⟩ := compact_tube hW hx.1 hX
  obtain ⟨Mr,hMr⟩ := hx.2 A hA hAX
  obtain ⟨Ms,hMs⟩ := hy.2 _ hB hY
  have w : ∀ z ∈ Z, a ≤ collapse z (.inr ()) :=
    fun z h => hw _ (Set.mem_image_of_mem _ h)
  have g : ∀ z ∈ Z, holdsTube A δ (collapse z) :=
    fun z h => hg _ (Set.mem_image_of_mem _ h)
  exact ⟨A,hA,hAX,Mr,Ms,a,δ,ha,hδ,hMr,hMs,w,g,
    projected_threshold ha hδ hMr hMs w g (fun _ h => Set.mem_image_of_mem _ h)⟩

theorem transport (hx : asymptoticCone K X) (hy : asymptoticCone K Y) :
    asymptoticCone K (gluedCone X Y) := by
  refine ⟨glued_open hx.1 hy.1,?_⟩
  intro Z hz he
  obtain ⟨_,_,_,Mr,Ms,a,δ,_,_,_,_,_,_,h⟩ := transported_compact hx hy hz he
  exact ⟨_,h⟩

end
end BiranII
