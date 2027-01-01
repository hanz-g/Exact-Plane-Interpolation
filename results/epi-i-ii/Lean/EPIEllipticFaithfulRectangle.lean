import EPIEllipticAbsoluteJets

/-! One finite jet detects the whole finite-dimensional space. Its height works over every field extension. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open PowerSeries Module LinearMap
open scoped TensorProduct Classical
variable {K : Type*} [Field K] {S : Type*} [Field S] [Algebra K S]
    {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ}

theorem detects_rectangle [FiniteDimensional K V] (F : V →ₗ[K] Rows K n)
    (i : Function.Injective F) :
    ∃ r : ℕ, Function.Injective (readJet (fun _ => (r : ℤ)) F) := by
  let H (r : ℕ) := ker (readJet (fun _ => (r : ℤ)) F)
  obtain ⟨_,⟨r,rfl⟩,m⟩ := Nat.lt_wfRel.wf.has_min
    (Set.range fun t => finrank K (H t)) (Set.range_nonempty _)
  refine ⟨r,ker_eq_bot.mp (ker_eq_bot'.mpr ?_)⟩
  intro x hx
  apply i
  rw [map_zero]
  funext j
  apply PowerSeries.ext
  intro k
  let l := r+k+1
  have h : H l ≤ H r := by
    intro y hy
    apply (mem_readJet _ _ _).mpr
    intro a b c
    exact (mem_readJet _ _ _).mp hy a b (by dsimp [l]; omega)
  have e := Submodule.eq_of_le_of_finrank_le h (le_of_not_gt (m _ ⟨l,rfl⟩))
  have u : x ∈ H l := e.symm ▸ (show x ∈ H r from mem_ker.mpr hx)
  rw [Pi.zero_apply,map_zero]
  exact (mem_readJet _ _ _).mp u j k (by dsimp [l]; omega)

theorem extend_injective (S : Type*) [Field S] [Algebra K S]
    {m : ℕ → ℤ} {F : V →ₗ[K] Rows K n}
    (h : Function.Injective (readJet m F)) :
    Function.Injective (readJet m (extendRows S F)) := by
  rw [← ker_eq_bot,kernel_extend,ker_baseChange,ker_eq_bot.mpr h]
  simp

end
end EPI.Elliptic
