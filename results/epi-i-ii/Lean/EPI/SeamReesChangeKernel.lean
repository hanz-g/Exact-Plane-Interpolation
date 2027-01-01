import EPI.SeamReesChangePeel

/-! The homogeneous relations of the two generators form the principal Rees ideal, by a degree induction. -/
namespace EPI.Incidence.Coble.ReesChange
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {P Q F G : Bin A} {j h a b d u v : A}
variable {σ : A →+* B} {τ : B →+* R} {x y : B}

structure Sequence (j h : A) : Prop where
  parameter : ∀ a, h*a = 0 → a = 0
  residual : ∀ a, h ∣ j*a → h ∣ a

def relation (j h : A) : Bin A := C h * X 0 - C j * X 1

theorem Sequence.many (l : Sequence j h) (n : ℕ) (r : h ∣ a * j^n) : h ∣ a := by
  induction n with
  | zero => simpa using r
  | succ n ih =>
    apply ih
    apply l.residual
    rw [pow_succ,← mul_assoc,mul_comm _ j] at r
    exact r

theorem Sequence.kernel (l : Sequence j h) (k : P.IsHomogeneous m) (r : atPair j h P = 0) :
    relation j h ∣ P := by
  induction m generalizing P with
  | zero =>
    rw [constant (j:=j) (h:=h) k,r,map_zero]
    exact dvd_zero _
  | succ n ih =>
    obtain ⟨a,Q,v,p⟩ := head_tail k
    rw [p,map_add,map_mul,map_pow,pair_const,pair_left,map_mul,pair_right] at r
    have t : h ∣ a*j^(n+1) := ⟨-atPair j h Q,by rw [mul_neg];exact eq_neg_of_add_eq_zero_left r⟩
    obtain ⟨b,rfl⟩ := l.many _ t
    let R := Q + C (b*j) * X 0 ^ n
    have e : R.IsHomogeneous n := v.add ((isHomogeneous_X_pow _ _).C_mul _)
    have w : atPair j h R = 0 := by
      apply l.parameter
      dsimp only [R]
      rw [map_add,map_mul,pair_const,map_pow,pair_left]
      rw [pow_succ] at r
      linear_combination r
    have u : P = relation j h * (C b * X 0 ^ n) + X 1 * R := by
      dsimp only [R]
      rw [p,relation,map_mul,map_mul,pow_succ]
      ring
    rw [u]
    exact dvd_add (dvd_mul_right ..) (dvd_mul_of_dvd_right (ih e w) _)

end
end EPI.Incidence.Coble.ReesChange
