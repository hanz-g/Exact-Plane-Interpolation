import EPIIIndependentLaurentPrefixCosts

namespace EPI.Polar.IndependentLaurent.Literal
open EPI.Polar.IndependentLaurent
set_option autoImplicit false
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- For the original ordered label slots, strict across-prefix costs
make the actual initial squarefree monomial unique, for the fixed count
at each label and coordinatewise no greater shifted pole exponents. -/
theorem literal_ordered_prefix_unique
    (a b : I → ℕ) (h : a ≤ b)
    (c : (Σ i, Fin (b i)) → ℕ)
    (d : (Σ i, Fin (b i)) →₀ ℕ) (hd : ∀ j, d j ≤ 1)
    (hCounts : pushExponent (fun j => Finsupp.single j.1 1) d =
      pushExponent (fun j => Finsupp.single j.1 1) (prefixExponent a b h))
    (hWeights : pushExponent (fun j => Finsupp.single j.1 (c j)) d ≤
      pushExponent (fun j => Finsupp.single j.1 (c j)) (prefixExponent a b h))
    (hStrict : ∀ i (x y : Fin (b i)), x.val < a i → a i ≤ y.val →
      c ⟨i, x⟩ < c ⟨i, y⟩) :
    ∀ j, d j = if j.2.val < a j.1 then 1 else 0 := by
  have hEq := ordered_prefix_unique a b h c d hd hCounts hWeights hStrict
  intro j
  rw [hEq, prefixExponent_apply]

end
end EPI.Polar.IndependentLaurent.Literal
