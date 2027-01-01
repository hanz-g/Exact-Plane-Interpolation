import EPIPaperICommonSymmetricTransition

/-! The order in the manuscript counts quotient vectors. Translate the library's distinguished-vector counts by subtracting from the total degree. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v
variable {A B : Type u} [CommRing A] [CommRing B] {m : ℕ}
variable {V : Type v} [AddCommGroup V] [Module A V]

open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
variable {W : Type v} [AddCommGroup W] [Module B W] {φ : A →+* B}

def flag (J : Ideal A) (u : ℕ → ℕ) (m : ℕ) : Submodule A (Fin (m+1) → A) :=
  filtered (fun i => J ^ u i) m

theorem read (b : Module.Basis Bool A V) (x : homogeneousSubmodule A V m) (s : Sym Bool m) :
    (write b m).symm x (index m s) = (b.symmetricAlgebraHomogeneous m).repr x s := by
  change (monomials b m).repr x (index m s) = _
  rw [monomials,Module.Basis.repr_reindex_apply,Equiv.symm_apply_apply]

theorem degree (s : Sym Bool m) :
    (index m s).val = m - (s : Multiset Bool).count false := by
  have e := length (s : Multiset Bool)
  rw [Sym.card_coe] at e
  change (s : Multiset Bool).count true = _
  omega

theorem flag_iff (b : Module.Basis Bool A V) (J : Ideal A) (u : ℕ → ℕ)
    (x : homogeneousSubmodule A V m) :
    (write b m).symm x ∈ flag J u m ↔ ∀ s : Sym Bool m,
      (b.symmetricAlgebraHomogeneous m).repr x s ∈ J ^ u (m - (s : Multiset Bool).count false) := by
  constructor
  · intro t s
    rw [← degree,← read]
    exact t _
  intro t j
  obtain ⟨s,rfl⟩ := (index m).surjective j
  change (write b m).symm x (index m s) ∈ J ^ u (index m s).val
  rw [read,degree]
  exact t _

theorem descending (J : Ideal A) {u : ℕ → ℕ} (h : Monotone u) :
    Antitone (fun i => J ^ u i) := fun _ _ e => Ideal.pow_le_pow_right (h e)

theorem flag_shift (J : Ideal A) {u : ℕ → ℕ} (h : Monotone u)
    (c : Aˣ) (z : A) (v : Fin (m+1) → A) :
    shift (c : A) z v ∈ flag J u m ↔ v ∈ flag J u m :=
  shift_iff (descending J h) c z v

theorem principal_flag (s : A) (q p a c m : ℕ) :
    flag (Ideal.span {s}) (order q p a c) m = filtered (profileIdeals s q p a c) m := by
  unfold flag profileIdeals
  simp only [Ideal.span_singleton_pow]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
