import EPI.SeamFlatEliminate

/-! After inverting the chosen denominator in the actual quotient, multiplication by the base parameter is injective. -/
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

def pairIdeal (f g : A) : Ideal A := Ideal.span {f,g}

abbrev SliceRing (f g : A) := A ⧸ pairIdeal f g

abbrev push (f g : A) : A →+* SliceRing f g := Ideal.Quotient.mk (pairIdeal f g)

def Clears (h d : R) := ∀ x, h*x = 0 → d*x = 0

theorem Specialization.clears [IsDomain B] (l : Specialization σ h)
    (w : σ f ≠ 0) (t : DivisorTest (σ f) (σ g) (σ d)) :
    Clears (push f g h) (push f g d) := by
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  change push f g h * push f g x = 0 → push f g d * push f g x = 0
  rw [← map_mul,← map_mul,push,Ideal.Quotient.eq_zero_iff_mem,
    Ideal.Quotient.eq_zero_iff_mem,pairIdeal,Ideal.mem_span_pair,Ideal.mem_span_pair]
  rintro ⟨p,q,k⟩
  rw [mul_comm p,mul_comm q] at k
  obtain ⟨a,b,u⟩ := l.eliminate w t k.symm
  exact ⟨a,b,by rw [u,mul_comm a,mul_comm b]⟩

theorem Clears.localize {S : Type*} [CommRing S] [Algebra A S]
    [IsLocalization.Away d S] (k : Clears h d) (y : S)
    (e : algebraMap A S h * y = 0) : y = 0 := by
  obtain ⟨⟨x,r⟩,b⟩ := IsLocalization.surj (Submonoid.powers d) y
  change y * algebraMap A S r.val = algebraMap A S x at b
  have n : algebraMap A S (h*x) = algebraMap A S 0 := by
    rw [map_mul,← b,← mul_assoc,e,zero_mul,map_zero]
  obtain ⟨c,t⟩ := IsLocalization.exists_of_eq (M:=Submonoid.powers d) n
  rw [mul_zero,mul_left_comm] at t
  have z := congrArg (algebraMap A S) (k _ t)
  rw [map_mul,map_mul,map_zero] at z
  have p := IsLocalization.map_units S (⟨d,Submonoid.mem_powers d⟩ : Submonoid.powers d)
  have j := (IsLocalization.map_units S c).mul_left_cancel
    (p.mul_left_cancel (z.trans (mul_zero _).symm) |>.trans (mul_zero _).symm)
  exact (IsLocalization.map_units S r).mul_right_cancel (b.trans (j.trans (zero_mul _).symm))
end
end EPI.Incidence.Coble.SeamFlat
