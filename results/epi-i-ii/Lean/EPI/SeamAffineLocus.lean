import EPI.SeamFlatResult

/-! Closed points of a prime plane curve detect divisibility, and a common factor forces tangent gradients at every one of its zeros. -/
namespace EPI.Incidence.Coble.SeamAffine
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.Overlap EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.SeamFlat
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {j h a b d u v f g x : A} {σ : A →+* B}

open MvPolynomial Image
variable {z w : Fin 2 → K} {F G P Q D : Bin K} {S T : Expansion K m}
variable {α : Type*} [Fintype α] {u : α → Fin 2 → K}

theorem common_tangent (p : eval z D = 0) (b : D ∣ F) (c : D ∣ G) :
    FastSmooth.Tangent z F G := by
  obtain ⟨a,rfl⟩ := b
  obtain ⟨q,rfl⟩ := c
  intro k j
  simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,p,zero_mul,zero_add]
  ring

theorem vanishing [IsAlgClosed K] (h : Prime D)
    (e : ∀ z, eval z D = 0 → eval z P = 0) : D ∣ P := by
  have : (Ideal.span {D}).IsPrime := (Ideal.span_singleton_prime h.ne_zero).mpr h
  apply Ideal.mem_span_singleton.mp
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K:=K) (Ideal.span {D})]
  intro z hz
  have w := hz D (Ideal.subset_span (Set.mem_singleton _))
  rw [aeval_eq_eval] at w ⊢
  exact e z w

theorem prime_zero [IsAlgClosed K] (h : Prime D) : ∃ z, eval z D = 0 := by
  by_contra! w
  exact h.not_dvd_one (vanishing h fun z k => (w z k).elim)
end
end EPI.Incidence.Coble.SeamAffine
