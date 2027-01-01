import EPI.SeamFlatClosure

/-! The same divisibility certificate says precisely that the special divisor is also Cartier on the chosen open of the reducible surface. -/
namespace EPI.Incidence.Coble.SeamFlat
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
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.CenterMeet
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {j h a b d u v f g x : A} {σ : A →+* B}

open Polynomial
variable {P Q D : Polynomial A} {J : A}

variable {S : Expansion K m} {z : Fin 2 → K}

variable {d₀ : Bin K} {i : Face}

abbrev Hyp (f : A) := A ⧸ Ideal.span {f}
abbrev hypMap (f : A) : A →+* Hyp f := Ideal.Quotient.mk _
abbrev Basic (f d : A) := Localization.Away (hypMap f d)
def localized (f d : A) : A →+* Basic f d :=
  (algebraMap (Hyp f) (Basic f d)).comp (hypMap f)

theorem DivisorTest.clears (l : DivisorTest f g d) :
    Clears (hypMap f g) (hypMap f d) := by
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  change hypMap f g * hypMap f x = 0 → hypMap f d * hypMap f x = 0
  rw [← map_mul,← map_mul,hypMap,Ideal.Quotient.eq_zero_iff_mem,
    Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  exact l _

theorem Clears.regular {S : Type*} [CommRing S] [Algebra A S]
    [IsLocalization.Away d S] (l : Clears h d) : IsRegular (algebraMap A S h) := by
  rw [isRegular_iff_mem_nonZeroDivisors,mem_nonZeroDivisors_iff_right]
  intro y k
  rw [mul_comm] at k
  exact l.localize y k

theorem DivisorTest.regular (l : DivisorTest f g d) : IsRegular (localized f d g) :=
  Clears.regular (A:=Hyp f) (S:=Basic f d) l.clears

theorem DivisorTest.enlarge (l : DivisorTest f g d) (p : d ∣ u) : DivisorTest f g u :=
  fun _ t => (l _ t).trans (mul_dvd_mul_right p _)
end
end EPI.Incidence.Coble.SeamFlat
