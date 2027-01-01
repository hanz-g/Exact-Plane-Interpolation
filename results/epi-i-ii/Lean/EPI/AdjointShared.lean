import EPI.AdjointIsolate

/-! A pencil with nontrivial kernels at every parameter yields a common
kernel in a bounded range of later degrees. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

variable {a b l : R K} {s t : K}

theorem common [Infinite K] (q : Small a) (r : Small b)
    (h : ∀ t : K, ∃ u, Live f g n u ∧ Killed f g n (motion a b t) u ∧ Killed f g n l u) :
    ∃ k, n ≤ k ∧ k ≤ n+tri n ∧ Shared f g a b l k := by
  by_contra! e
  let ι := Fin (tri n+1)
  let z : ι ↪ K := ⟨fun i => Infinite.natEmbedding K i.val,
    fun _ _ t => Fin.ext ((Infinite.natEmbedding K).injective t)⟩
  choose V p x b₀ using (fun i : ι => h (z i))
  let W : ι → cut K n := fun i => ⟨V i, (p i).1⟩
  have ind : LinearIndependent K W := by
    rw [Fintype.linearIndependent_iff]
    intro c j i
    have u := congrArg (cut K n).subtype j
    simp only [map_sum,map_smul,map_zero,Submodule.subtype_apply,W] at u
    let S := Finset.univ.erase i
    refine isolate q r z i c S (Finset.notMem_erase _ _) z.injective V (fun k _ => p k)
      x b₀ (fun k l t => e k l ?_) ?_
    · have m : S.card ≤ tri n + 1 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
      omega
    rw [show S = Finset.univ.erase i by rfl,Finset.add_sum_erase _ (fun y => c y • V y) (Finset.mem_univ i),u]
    exact zero_mem _
  have l := ind.fintype_card_le_finrank
  rw [cut_size,show Fintype.card ι = tri n + 1 from Fintype.card_fin _] at l
  omega

end
end EPI.Adjoint
