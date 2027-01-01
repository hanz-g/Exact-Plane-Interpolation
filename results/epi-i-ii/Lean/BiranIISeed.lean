import BiranIISingleton

/-! Positive, nonempty, compact-uniform exact cones indexed by point count. -/
namespace BiranII
noncomputable section
variable (K : Type*) [Field K] [CharZero K]

def hasCone (K : Type*) [Field K] (n : ℕ) : Prop :=
  ∃ X : Set (Fin n → ℝ), X.Nonempty ∧ asymptoticCone K X

theorem has_cone_of_labels {ι : Type*} [Fintype ι] {X : Set (ι → ℝ)} {n : ℕ}
    (e : Fintype.card ι = n) (hne : X.Nonempty) (h : asymptoticCone K X) :
    hasCone K n := by
  let b := (Fintype.equivFinOfCardEq e).symm
  obtain ⟨x,hx⟩ := hne
  exact ⟨renamed b X,⟨_,renamed_mem b X hx⟩,rename_cone b X h⟩

theorem seed_one : hasCone K 1 := by
  apply has_cone_of_labels K (X := positiveSphere Unit) (by simp)
  · exact ⟨fun _ => 1,fun _ => zero_lt_one, by simp [radius]⟩
  refine ⟨⟨Set.Subset.rfl,_,open_pos,?_⟩,fun _ _ _ => ⟨0,?_⟩⟩
  · ext x
    exact and_comm
  · exact fun n _ _ _ d => singleton_exact K n (d+1)

theorem step_cone {r s : ℕ} (hr : hasCone K (r+1)) (hs : hasCone K s)
    (hp : 0 < s) : hasCone K (r+s) := by
  let _ : Nonempty (Fin s) := ⟨⟨0,hp⟩⟩
  let e : Fin r ⊕ Unit ≃ Fin (r+1) := Fintype.equivFinOfCardEq (by simp)
  obtain ⟨X,⟨x,hx⟩,g⟩ := hr
  obtain ⟨Y,⟨y,hy⟩,f⟩ := hs
  have a := rename_cone e X g
  refine has_cone_of_labels K (by simp) ?_ (transport a f)
  rw [glued_image a.1.1 f.1.1]
  exact ⟨_,Set.mem_image_of_mem _ (show (x ∘ e,y) ∈ renamed e X ×ˢ Y from
    ⟨renamed_mem e X hx,hy⟩)⟩

theorem seed_ten (base : ∀ r, 10 ≤ r → r ≤ 18 → hasCone K r)
    (n : ℕ) (hn : 10 ≤ n) : hasCone K n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n ≤ 18
    · exact base n hn h
    have g := ih (n-10+1) (by omega) (by omega)
    rw [show n = n-10+10 by omega]
    exact step_cone K g (base 10 le_rfl (by decide)) (by decide)

end
end BiranII
