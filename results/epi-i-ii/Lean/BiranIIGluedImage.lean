import BiranIISphereMaps

/-! Relative openness and equality with the image of the block map. -/
namespace BiranII
noncomputable section
variable {α ι : Type*} [Fintype α] [Fintype ι] [Nonempty ι]
  {X : Set (α ⊕ Unit → ℝ)} {Y : Set (ι → ℝ)}

def gluedCone (X : Set (α ⊕ Unit → ℝ)) (Y : Set (ι → ℝ)) : Set (α ⊕ ι → ℝ) :=
  {v | v ∈ positiveSphere _ ∧ collapse v ∈ X ∧ peelBlock v ∈ Y}

theorem glued_image (hx : X ⊆ positiveSphere _) (hy : Y ⊆ positiveSphere _) :
    gluedCone X Y = (fun z => insertBlock z.1 z.2) '' (X ×ˢ Y) := by
  ext z
  constructor
  · intro h
    exact ⟨(collapse z,peelBlock z),⟨h.2.1,h.2.2⟩,insert_peel h.1.1⟩
  · rintro ⟨⟨x,y⟩,⟨a,b⟩,rfl⟩
    have u := hx a
    have v := hy b
    exact ⟨inserted_positive u v,(collapse_insert u v).symm ▸ a,(peel_insert u v).symm ▸ b⟩

theorem glued_open (hx : sphereOpen X) (hy : sphereOpen Y) :
    sphereOpen (gluedCone X Y) := by
  obtain ⟨_,U,hu,rfl⟩ := hx
  obtain ⟨_,V,hv,rfl⟩ := hy
  refine ⟨fun _ h => h.1,_,(continuous_collapse.isOpen_preimage _ hu).inter
    (continuous_peel.isOpen_inter_preimage open_pos hv),?_⟩
  ext z
  constructor
  · intro h
    exact ⟨h.1.2,h.2.1.2,h.1.1,h.2.2.2⟩
  · rintro ⟨hz,hc,hp,hb⟩
    exact ⟨⟨hp,hz⟩,⟨(collapse_radius z).trans hz,hc⟩,
      ⟨unit_order_norm _ (positive_tail hp),hb⟩⟩

end
end BiranII
