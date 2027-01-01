import EPI.AdjointProper

/-! Both numerical consequences of nefness, on the same actual plane
system of proper points. The upper calculation is over the coefficient field. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

open EPI.Quartet.Criteria EPI.Endpoint
variable {ι : Type*} [Fintype ι] (p : ι → K × K) (w : ι → ℕ)

theorem proper_low (a : PointNef p w) (h : 0 < planeDim w p (d+1)) :
    normSq w ≤ d^2 := by
  rw [← filtered_rank,finrank_pos_iff,Submodule.nontrivial_iff_ne_bot,Submodule.ne_bot_iff] at h
  obtain ⟨f,t,j⟩ := h
  rw [mem_filtered] at t
  have l := a f j w t.2
  rw [self_product,pow_two] at l
  by_cases z : normSq w = 0
  · omega
  exact (Nat.le_of_mul_le_mul_left l (Nat.pos_of_ne_zero z)).trans
    (Nat.pow_le_pow_left (Nat.le_of_lt_succ (t.1.resolve_left j)) 2)

theorem proper_tests [Infinite K] (hp : Function.Injective p) (a : PointNef p w)
    (b : PointNef p (above w)) :
    Tests (planeDim w p) (jetLength w) (normSq w) (total w) (Fintype.card ι) := by
  refine ⟨length_identity _,fun _ => proper_low p w a,?_⟩
  intro d x
  rw [← above_norm] at x
  exact (proper_high p w hp b x).le

omit [Fintype ι] in
theorem proper_profile : Profile (planeDim w p) := by
  have s : Filtered (filtered w p) := by
    constructor
    · exact filtered_zero ..
    · intro d f a
      rw [filtered_step,mem_system] at a
      exact a.1
    · intro d f
      rw [mem_filtered,filtered_step,mem_system]
      constructor
      · rintro ⟨x,y⟩
        have z : f.totalDegree ≤ d := by
          rcases x with rfl|x
          · simp
          omega
        exact ⟨⟨z,y⟩,(vanish z).mpr x⟩
      · rintro ⟨⟨x,y⟩,z⟩
        exact ⟨(vanish x).mp z,y⟩
    · intro d f a i
      rw [filtered_step,mem_system] at a
      rw [filtered_step,mem_system]
      refine ⟨?_,fun j => Ideal.mul_mem_left _ _ (a.2 j)⟩
      apply (totalDegree_mul ..).trans
      rw [totalDegree_X,add_comm]
      exact Nat.add_le_add_right a.1 1
  simpa only [filtered_rank] using s.profile

end
end EPI.Adjoint
