import EPI.SeamReesChangeParameter

/-! Equivalence of both the Rees and the curve equation wherever the change of generators and the change of section are units. -/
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

structure Comparison (j h a b d : A) (P Q : Bin A) (m : ℕ) : Prop where
  seq : Sequence j h
  source : P.IsHomogeneous m
  target : Q.IsHomogeneous m
  value : atPair (a*j+b*h) h P = d * atPair j h Q

def Vanishes (P : Bin A) (σ : A →+* B) (x y : B) :=
  atPair x y (MvPolynomial.map σ P) = 0

def Locus (j h : A) (P : Bin A) (σ : A →+* B) (x y : B) :=
  On j h σ x y ∧ Vanishes P σ x y

theorem on_iff (l : IsUnit (σ a)) :
    On (a*j+b*h) h σ (σ a * x + σ b * y) y ↔ On j h σ x y := by
  refine ⟨fun d => ?_,fun t => t.change a b⟩
  apply l.mul_left_cancel
  unfold On at d
  rw [map_add,map_mul,map_mul] at d
  linear_combination d

theorem Comparison.rescale (c : Comparison j h a b d P Q m) (t : On j h σ x y) :
    atPair (σ a * x + σ b * y) y (MvPolynomial.map σ P) =
      σ d * atPair x y (MvPolynomial.map σ Q) :=
  c.seq.change c.source c.target c.value t

theorem Comparison.iff (c : Comparison j h a b d P Q m)
    (l : IsUnit (σ a)) (u : IsUnit (σ d)) :
    Locus (a*j+b*h) h P σ (σ a*x+σ b*y) y ↔ Locus j h Q σ x y := by
  simp only [Locus,on_iff l]
  exact and_congr_right fun t => by
    unfold Vanishes
    rw [c.rescale t]
    exact ⟨fun w => u.mul_left_cancel (w.trans (mul_zero _).symm),
      fun w => by rw [w,mul_zero]⟩

end
end EPI.Incidence.Coble.ReesChange
