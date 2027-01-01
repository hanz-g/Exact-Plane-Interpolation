import EPI.SeamAffineUnit

/-! Removing the auxiliary open entirely. The unlocalized two-equation coordinate ring is flat and its special equation is still a non-zero-divisor. -/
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

structure Entire (S : Expansion K m) : Prop where
  base : residualBase S ≠ 0
  leading : residualRows S 0 ≠ 0
  test : ∀ i, DivisorTest (SeamFlat.residue K (space i S)) (SeamFlat.residue K (divisor i S)) 1

theorem entire (p : regular S z) (l : ∀ d, Guard S d → IsUnit d) : Entire S := by
  obtain ⟨d,a⟩ := patch_exists p
  have b := l d a.toGuard
  exact ⟨a.base_ne,a.leading_ne,fun i => (a.test i).enlarge
    (b.map Polynomial.C).dvd⟩

theorem clear_one {u : A} (t : Clears u 1) : IsRegular u := by
  rw [isRegular_iff_mem_nonZeroDivisors,mem_nonZeroDivisors_iff_right]
  intro y q
  rw [mul_comm] at q
  simpa only [one_mul] using t _ q

theorem special_reg {u v : A} (t : DivisorTest u v 1) : IsRegular (hypMap u v) := by
  have a := t.clears
  rw [map_one] at a
  exact clear_one a

abbrev Curve (S : Expansion K m) (i : Face) := SliceRing (space i S) (divisor i S)

def sectionMap (S : Expansion K m) (i : Face) : Ambient K →+* Curve S i :=
  SeamFlat.push (space i S) (divisor i S)

theorem Entire.regular_step (h : Entire S) (i : Face) :
    IsRegular (sectionMap S i (vertical K)) := by
  have d := h.test i
  rw [← map_one (SeamFlat.residue K)] at d
  have w := (specializes K).clears (surface_ne h.base i) d
  rw [map_one] at w
  exact clear_one w

theorem Entire.flat (h : Entire S) (i : Face) :
    Module.Flat (PowerSeries K) (Curve S i) := by
  refine flat_of_parameter (K:=K) (R:=Curve S i) ?_
  intro y q
  have k := h.regular_step i
  exact k.left (q.trans (mul_zero _).symm)
end
end EPI.Incidence.Coble.SeamAffine
