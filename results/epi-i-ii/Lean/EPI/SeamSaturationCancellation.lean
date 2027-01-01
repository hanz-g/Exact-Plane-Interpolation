import EPI.SeamSaturationAffine

/-! Cancelling the entire exceptional power using a single regularity hypothesis on the residual equation. -/
namespace EPI.Incidence.Coble.Saturation
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open EPI.Incidence.Coble.Hypersurface
open EPI.Incidence.Coble.Copies (SpecOf)
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec)
variable {R S : Type u} [CommRing R] [CommRing S] {a b : R} {n : ℕ}
def Cancels (a b : R) := ∀ x : R, b ∣ a * x → b ∣ x

theorem prime_cancel [IsDomain R] (p : Prime a) (t : ¬ a ∣ b) : Cancels a b := by
  rintro x ⟨y,h⟩
  obtain ⟨z,rfl⟩ := (p.dvd_mul.mp (show a ∣ b * y from h ▸ dvd_mul_right a x)).resolve_left t
  exact ⟨z,mul_left_cancel₀ p.ne_zero (h.trans (mul_left_comm b a z))⟩

theorem powers (h : Cancels a b) (n : ℕ) : Cancels (a ^ n) b := by
  induction n with
  | zero =>
    intro x z
    simpa only [pow_zero,one_mul] using z
  | succ n ih =>
    intro x z
    rw [pow_succ',mul_assoc] at z
    exact ih x (h _ z)

theorem contract (h : Cancels a b) (S : Type u) [CommRing S] [Algebra R S]
    [IsLocalization.Away a S] :
    ((Ideal.span {b}).map (algebraMap R S)).comap (algebraMap R S) = Ideal.span {b} := by
  refine le_antisymm ?_ Ideal.le_comap_map
  intro x t
  rw [Ideal.mem_comap,IsLocalization.algebraMap_mem_map_algebraMap_iff (.powers a)] at t
  obtain ⟨_,⟨n,rfl⟩,q⟩ := t
  exact Ideal.mem_span_singleton.mpr (powers h n x (Ideal.mem_span_singleton.mp q))

theorem localized (h : Cancels a b) (n : ℕ) (S : Type u) [CommRing S] [Algebra R S]
    [IsLocalization.Away a S] :
    ((Ideal.span {a ^ n * b}).map (algebraMap R S)).comap (algebraMap R S) = Ideal.span {b} := by
  rw [← contract h S]
  congr 1
  rw [Ideal.map_span,Ideal.map_span,Set.image_singleton,Set.image_singleton,map_mul,map_pow,
    mul_comm,Ideal.span_singleton_mul_right_unit ((IsLocalization.Away.algebraMap_isUnit a).pow n)]

end
end EPI.Incidence.Coble.Saturation
