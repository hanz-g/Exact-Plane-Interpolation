import V04PointJetIdealPower

namespace PlanarI.V04.PointJet.Audit
open MvPolynomial
noncomputable section

def expPair (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

theorem expPair_degree (i j : ℕ) : (expPair i j).degree = i+j := by
  simp [expPair]

theorem expPair_exhaustive (d : Fin 2 →₀ ℕ) : expPair (d 0) (d 1) = d := by
  ext s
  have ht := s.isLt
  have hs : s.val = 0 ∨ s.val=1 := by omega
  rcases hs with h | h
  · have he : s=0 := Fin.ext h
    subst s; simp [expPair]
  · have he : s=1 := Fin.ext h
    subst s; simp [expPair]

/-- Explicit point-ideal generators, original two Taylor indices and their exact
ordinary total degree. This is an affine statement, not a section pushforward. -/
theorem two_variable_point_ideal_pow_exact {R : Type*} [CommRing R]
    (a : Fin 2 → R) (n : ℕ) (p : MvPolynomial (Fin 2) R) :
    p ∈ (Ideal.span (Set.range (fun i => (X i : MvPolynomial (Fin 2) R) - C (a i)))) ^ n ↔
      ∀ i j : ℕ, i+j<n →
        ((MvPolynomial.aeval (fun t => X t + C (a t))) p).coeff
          (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j) = 0 := by
  rw [← pointIdeal_eq_span_shifted, mem_pointIdeal_pow_iff]
  change (∀ d : Fin 2 →₀ ℕ, d.degree < n → (translate a p).coeff d = 0) ↔
    (∀ i j : ℕ, i+j<n → (translate a p).coeff (expPair i j) = 0)
  constructor
  · intro h i j hij
    exact h _ (by simpa only [expPair_degree] using hij)
  · intro h d hd
    have hh : d 0+d 1<n := by
      rw [← expPair_degree,expPair_exhaustive]
      exact hd
    simpa only [expPair_exhaustive] using h (d 0) (d 1) hh

end

end PlanarI.V04.PointJet.Audit
