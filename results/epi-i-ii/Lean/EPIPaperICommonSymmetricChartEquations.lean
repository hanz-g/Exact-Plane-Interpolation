import EPIPaperICommonSymmetricContinuation

/-! Two coefficient identities for a projective recharting and a radial chart. Coefficients can be transported through any ring homomorphism. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v
variable {A B : Type u} [CommRing A] [CommRing B] {m : ℕ}
variable {V : Type v} [AddCommGroup V] [Module A V]

theorem diagonal (c : A) (v : Fin (m+1) → A) (i : Fin (m+1)) :
    shift c 0 v i = v i * c^i.val := by
  unfold shift
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [entry]
  intro j _ ij
  rcases lt_or_gt_of_ne ij with h|h
  · simp [entry,Nat.choose_eq_zero_of_lt (show j.val < i.val from h)]
  simp [entry,zero_pow (Nat.sub_pos_of_lt (show i.val < j.val from h)).ne']

theorem radial {R : Type*} [CommRing R] (ρ : A →+* B) (σ : R →+* B)
    (c z t : R) (v : Fin (m+1) → A) (w : Fin (m+1) → R)
    (g : A →+* R) (h : ∀ r, ρ r = σ (g r))
    (p : ∀ i, shift c z (g ∘ v) i = t * w i) :
    shift (σ c) (σ z) (ρ ∘ v) = σ t • (σ ∘ w) := by
  have e : ρ ∘ v = σ ∘ (g ∘ v) := funext fun i => h _
  rw [e]
  funext i
  rw [← map_shift,p,map_mul]
  rfl

theorem read_order (ρ : A →+* B) (t : A) (I : Ideal B)
    (h : ρ t ∈ I) (a b q p : ℕ) {v : Fin (m+1) → A}
    (k : v ∈ filtered (profileIdeals t q p a b) m) :
    ρ ∘ v ∈ flag I (order q p a b) m := by
  intro i
  obtain ⟨r,g⟩ := Ideal.mem_span_singleton.mp (k i)
  change ρ (v i) ∈ I ^ order q p a b i.val
  rw [g,map_mul,map_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow h _)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
