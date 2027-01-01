import EPI.AdjointCRT

/-! A failed interpolation map supplies an actual dual obstruction and
its algebra has finite length. The annihilating ideal always contains a
nonzero polynomial. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

variable (A : Ideal (R K))

theorem has_curve [Module.Finite K (R K ⧸ A)] : ∃ g ∈ A, g ≠ 0 := by
  let k := colength A + 1
  have b : colength A < tri k := by
    unfold k
    rw [tri_step]
    omega
  have l := piece_dim A k
  have j : finrank K (piece A k) ≤ colength A := Submodule.finrank_le _
  have y : 0 < finrank K (sections A k) := by omega
  let _ : Module.Finite K (sections A k) :=
    Module.Finite.of_injective (Submodule.inclusion
      (show sections A k ≤ cut K k from inf_le_left)) (Submodule.inclusion_injective _)
  rw [finrank_pos_iff,Submodule.nontrivial_iff_ne_bot,Submodule.ne_bot_iff] at y
  obtain ⟨g,r,e⟩ := y
  exact ⟨g,((mem_sections ..).mp r).2,e⟩

theorem obstruction [Module.Finite K (R K ⧸ A)]
    (e : finrank K (piece A n) < colength A) :
    ∃ φ : R K →ₗ[K] K, φ ≠ 0 ∧ ZeroBelow φ n ∧ A ≤ radical φ := by
  have r := Subspace.finrank_add_finrank_dualAnnihilator_eq (piece A n)
  have z : 0 < finrank K (piece A n).dualAnnihilator := by
    unfold colength at e
    omega
  have a : (piece A n).dualAnnihilator ≠ ⊥ := by
    intro t
    rw [t,finrank_bot] at z
    exact (Nat.lt_irrefl _ z)
  rw [Submodule.ne_bot_iff] at a
  obtain ⟨l,h,m⟩ := a
  let P := (proj A).toLinearMap
  refine ⟨l.comp P,?_,?_,included _ _ ?_⟩
  · intro t
    apply m
    apply LinearMap.ext
    intro y
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mkₐ_surjective K A y
    exact LinearMap.congr_fun t u
  · intro x t
    exact (Submodule.mem_dualAnnihilator _).mp h _ ((mem_piece A).mpr ⟨x,t,rfl⟩)
  · intro x t
    change l (proj A x) = 0
    rw [(proj_zero A).mpr t,map_zero]

end
end EPI.Adjoint
