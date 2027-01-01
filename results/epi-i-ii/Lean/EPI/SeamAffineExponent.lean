import EPI.SeamAffineFlat

/-! Exact saturation in the original polynomial algebra. A single colon by h to the stated normal degree suffices on both faces. -/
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

variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {p : K × K} {i : Fin 2} {j : Patch}

theorem Entire.special_cartier (h : Entire S) (i : Face) :
    IsRegular (hypMap (SeamFlat.residue K (space i S)) (SeamFlat.residue K (divisor i S))) :=
  special_reg (h.test i)

theorem cancel_regular {r : A} (a : IsRegular r) (x : A) (n : ℕ)
    (q : r^n*x = 0) : x = 0 := by
  induction n with
  | zero => simpa using q
  | succ n k =>
    rw [pow_succ',mul_assoc] at q
    exact k (a.left (q.trans (mul_zero _).symm))

theorem Entire.saturated (h : Entire S) (i : Face) (x : Ambient K) (n : ℕ) :
    vertical K ^ n * x ∈ strictIdeal S i ↔ x ∈ strictIdeal S i := by
  refine ⟨fun a => ?_,fun a => Ideal.mul_mem_left _ _ a⟩
  have t : sectionMap S i (vertical K ^ n * x) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr a
  rw [map_mul,map_pow] at t
  exact Ideal.Quotient.eq_zero_iff_mem.mp (cancel_regular (h.regular_step i) _ _ t)

theorem Entire.closure (h : Entire S) (i : Face) (x : Ambient K) :
    x ∈ strictIdeal S i ↔ ∃ n : ℕ, vertical K ^ n * x ∈ totalIdeal S i := by
  obtain ⟨b,d⟩ := strict_bounds h.base i
  exact ⟨fun w => ⟨m,d _ w⟩,fun ⟨n,w⟩ => (h.saturated i x n).mp (b w)⟩

theorem Entire.exponent (h : Entire S) (i : Face) (x : Ambient K) :
    x ∈ strictIdeal S i ↔ vertical K ^ m * x ∈ totalIdeal S i :=
  ⟨(strict_bounds h.base i).2 x,fun k => (h.closure i x).mpr ⟨_,k⟩⟩
end
end EPI.Incidence.Coble.SeamAffine
