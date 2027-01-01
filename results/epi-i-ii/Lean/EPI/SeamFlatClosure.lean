import EPI.SeamFlatIdeals

/-! Over the principal open the strict ideal is exactly the saturation of the pullback by the original parameter. No hidden vertical divisor survives. -/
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

def Near (I : Ideal A) (d x : A) := ∃ r : ℕ, d^r * x ∈ I

theorem Clears.powers (l : Clears h d) (n : ℕ) (x : A) (t : h^n * x = 0) : d^n * x = 0 := by
  induction n generalizing x with
  | zero => simpa only [pow_zero] using t
  | succ n ih =>
    rw [pow_succ',mul_assoc] at t
    have y := l _ t
    rw [mul_left_comm] at y
    rw [pow_succ,mul_assoc]
    exact ih _ y

theorem clears_near (l : Clears (push f g h) (push f g d))
    (t : Near (pairIdeal f g) d (h^n*x)) : Near (pairIdeal f g) d x := by
  obtain ⟨r,k⟩ := t
  rw [mul_left_comm] at k
  have z : push f g (h^n*(d^r*x)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr k
  rw [map_mul,map_pow] at z
  have y := l.powers n _ z
  rw [← map_pow,← map_mul] at y
  exact ⟨n+r,by rw [pow_add,mul_assoc];exact Ideal.Quotient.eq_zero_iff_mem.mp y⟩

theorem strict_closure (l : residualBase S ≠ 0) (i : Face)
    (k : Clears (push (space i S) (divisor i S) (vertical K))
      (push (space i S) (divisor i S) (denominator d₀))) (x : Ambient K) :
    Near (strictIdeal S i) (denominator d₀) x ↔
      ∃ n : ℕ, Near (totalIdeal S i) (denominator d₀) (vertical K ^ n * x) := by
  obtain ⟨a,b⟩ := strict_bounds l i
  constructor
  · rintro ⟨r,y⟩
    exact ⟨m,r,by rw [mul_left_comm];exact b _ y⟩
  rintro ⟨n,r,y⟩
  exact clears_near (n:=n) k ⟨r,a y⟩
end
end EPI.Incidence.Coble.SeamFlat
