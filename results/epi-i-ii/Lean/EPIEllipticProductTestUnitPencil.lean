import EPIEllipticProductTestThreeSystems

/-! A two-dimensional space containing one unit has a basis with an invertible first entry. The ambient jet ring need not be a domain. -/
namespace EPI.Elliptic.ProductTest
noncomputable section
set_option autoImplicit false
open LinearMap Module
open scoped Pointwise
variable {S R : Type*} [Field S] [CommRing R] [Algebra S R]
  {U V P W : Submodule S R} {a b : R} {d : ℕ}

theorem unit_pencil (u : finrank S P = 2) (h : a ∈ P) (ha : IsUnit a) :
    ∃ x y, P = Submodule.span S {x,y} ∧ IsUnit x := by
  let _ : Module.Finite S P := Module.finite_of_finrank_pos (by omega)
  have g : a ≠ 0 := by
    intro w
    have b : P = ⊥ := by
      apply bot_unique
      intro t _
      rw [Submodule.mem_bot]
      apply ha.mul_right_inj.mp
      simp [w]
    rw [b,finrank_bot] at u
    omega
  have j := finrank_span_singleton (K:=S) g
  obtain ⟨b,k,e⟩ : ∃ b ∈ P, b ∉ Submodule.span S {a} := by
    by_contra! m
    have i : P ≤ Submodule.span S {a} := m
    have r := Submodule.finrank_mono i
    omega
  let T := Submodule.span S {a,b}
  have f : T ≤ P := by
    apply Submodule.span_le.mpr
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | h'
    · exact h
    · exact (Set.mem_singleton_iff.mp h').symm ▸ k
  let _ : Module.Finite S T := Module.Finite.of_injective (Submodule.inclusion f)
    (Submodule.inclusion_injective f)
  have s : Submodule.span S {a} ≤ T := by
    apply Submodule.span_le.mpr
    exact Set.singleton_subset_iff.mpr (Submodule.subset_span (by simp))
  refine ⟨a,b,(Submodule.eq_of_le_of_finrank_le f ?_).symm,ha⟩
  by_contra! l
  have r := Submodule.eq_of_le_of_finrank_le s (by omega)
  apply e
  rw [r]
  exact Submodule.subset_span (by simp)

end
end EPI.Elliptic.ProductTest
