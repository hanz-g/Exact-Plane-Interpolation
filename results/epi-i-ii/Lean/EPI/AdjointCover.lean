import EPI.AdjointRegular

/-! The constant Hilbert function makes the regular linear multiplication
surjective. This decomposition descends to the affine quotient. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

variable {a b l : R K} {s t : K}

variable (hf : f ≠ 0) (hg : g ≠ 0) (h : IsRelPrime f g)
include hf hg h

theorem spans [Infinite K] (i : 1 ≤ f.totalDegree) (j : 1 ≤ g.totalDegree)
    (x : f.totalDegree+g.totalDegree ≤ n+1) :
    ∃ l : R K, Small l ∧
      multiple l (cut K n) ⊔ pair f g (n+1) = cut K (n+1) := by
  have p := pair_size hf hg h i j x
  have q := pair_size hf hg h i j (n:=n+1) (by omega)
  obtain ⟨l,u,z⟩ := regular hf hg h (n:=n) (by omega)
  have a : l ≠ 0 := by
    rintro rfl
    have s : cut K n ≤ pair f g n := fun v e => z v e (by simp)
    have b := Submodule.finrank_mono s
    rw [cut_size] at b
    have c := Nat.mul_pos i j
    omega
  have t : multiple l (cut K n) ⊓ pair f g (n+1) = multiple l (pair f g n) := by
    ext v
    rw [Submodule.mem_inf,mem_multiple,mem_multiple]
    constructor
    · rintro ⟨⟨w,b,rfl⟩,c⟩
      exact ⟨w,z w b c,rfl⟩
    rintro ⟨w,b,rfl⟩
    exact ⟨⟨w,pair_le hf hg _ b,rfl⟩,act _ _ u b⟩
  let _ : Module.Finite K (multiple l (cut K n)) := by unfold multiple;infer_instance
  refine ⟨l,u,Submodule.eq_of_le_of_finrank_le (sup_le ?_ (pair_le hf hg _)) ?_⟩
  · intro v e
    obtain ⟨w,b,rfl⟩ := (mem_multiple ..).mp e
    exact raise u b
  · have b := Submodule.finrank_sup_add_finrank_inf_eq (multiple l (cut K n)) (pair f g (n+1))
    rw [t,multiple_rank a,multiple_rank a,cut_size] at b
    rw [cut_size]
    omega

end
end EPI.Adjoint
