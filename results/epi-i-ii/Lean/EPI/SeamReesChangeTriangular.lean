import EPI.SeamReesChangeUnique

/-! A triangular change of local generators acts by the same matrix on the homogeneous normal equations. -/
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

def skew (a b : A) : Bin A →+* Bin A :=
  plug (C a * X 0 + C b * X 1) (X 1)

theorem skew_pair (a b u v : A) (P : Bin A) :
    atPair u v (skew a b P) = atPair (a*u+b*v) v P := by
  simp only [skew,pair_plug,map_add,map_mul,pair_const,pair_left,pair_right]

theorem skew_degree (p : P.IsHomogeneous m) (a b : A) :
    (skew a b P).IsHomogeneous m := by
  have r := plug_hom p (((isHomogeneous_X A (0 : Fin 2)).C_mul a).add
    ((isHomogeneous_X A (1 : Fin 2)).C_mul b)) (isHomogeneous_X A (1 : Fin 2))
  rw [one_mul] at r
  exact r

theorem skew_map (σ : A →+* B) (a b : A) (P : Bin A) :
    MvPolynomial.map σ (skew a b P) = skew (σ a) (σ b) (MvPolynomial.map σ P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [skew,plug]
  | add F G s t => rw [map_add,map_add,s,t,map_add,map_add]
  | mul_X F i s =>
    rw [map_mul,map_mul,s,map_mul,map_X,map_mul]
    fin_cases i <;> simp [skew,plug]

theorem Sequence.change (l : Sequence j h) (p : P.IsHomogeneous m) (q : Q.IsHomogeneous m)
    (e : atPair (a*j + b*h) h P = d * atPair j h Q) (t : On j h σ x y) :
    atPair (σ a*x + σ b*y) y (MvPolynomial.map σ P) =
      σ d * atPair x y (MvPolynomial.map σ Q) := by
  have r := l.multiple (skew_degree p a b) q (d:=d) (by rw [skew_pair,e]) t
  rwa [skew_map,skew_pair] at r

theorem On.change (t : On j h σ x y) (a b : A) :
    On (a*j + b*h) h σ (σ a*x + σ b*y) y := by
  unfold On at *
  rw [map_add,map_mul,map_mul]
  linear_combination σ a * t

end
end EPI.Incidence.Coble.ReesChange
