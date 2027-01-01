import BiranIISites

/-! Covariance and degree support of the actual homogeneous jet rows. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K : Type*} [Field K] {k s : ℕ}

theorem digit_vanish (a : K) {i j : ℕ} (h : i < j) : digit a i j = 0 := by
  simp [digit,Nat.choose_eq_zero_of_lt h]

theorem high_jet (p : K × K) (h : k < s) (x : Layer K k) :
    hasseLayer p k s x = 0 := by
  change ∑ i, x i • deltaJet p i.val i.rev.val s = 0
  refine Finset.sum_eq_zero ?_
  intro i _
  have e : deltaJet p i.val i.rev.val s = 0 := by
    funext j
    unfold deltaJet
    by_cases h₁ : i.val < j.val
    · rw [digit_vanish _ h₁,zero_mul]; rfl
    · have a := rev_total i
      have b := rev_total j
      rw [digit_vanish _ (show i.rev.val < j.rev.val by omega),mul_zero]; rfl
  rw [e,smul_zero]

theorem hasse_transport [Infinite K] {G : (K × K) ≃ₗ[K] (K × K)}
    {g : Layer K k ≃ₗ[K] Layer K k} {f : Layer K s ≃ₗ[K] Layer K s}
    (hg : represents g G) (hf : represents f G) (p : K × K) (x : Layer K k) :
    hasseLayer p k s (g x) = f (hasseLayer (G p) k s x) := by
  rw [← sub_eq_zero]
  apply (hom_zero_iff _).mpr
  intro w
  have e : restrictLine p w (g x) = restrictLine (G p) (G w) x := by
    apply Polynomial.funext
    intro t
    rw [restrictLine_eval,hg,restrictLine_eval,map_add,map_smul]
  change valueMap K s w _ = 0
  rw [map_sub,sub_eq_zero]
  change homValue (hasseLayer p k s (g x)) w = homValue (f (hasseLayer (G p) k s x)) w
  rw [hf,← hasseLayer_line,← hasseLayer_line,e]

end
end BiranII
