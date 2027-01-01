import EPI.NormalArcExpansion

/-! A chain rule over an arbitrary place with a chosen first derivative. The second coefficient after moving a point is the translated sum of the coefficient derivative and the directional derivative. -/
namespace EPI.Incidence.Coble.Normal
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.Torsion
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open Image EPI.Leading
variable {e : FieldOfDefinition →+* K}

variable {d m n : ℕ} {P : K × K} {Q : L × L} {U : Vec K}

variable {A : Arc p} {x dx y dy : K} {b c : L}

variable {u : Motion K} {df dr : R K}
open EPI.Leading

def Developed (A : Arc p) (f df : R K) (g : R L) :=
  ∀ (P : K × K) (Q : L × L) (U : Vec K),
    (∀ j, Lead A (markCoordinate P j) (U j) (markCoordinate Q j)) →
    Expansion A (shift P f) (shift P (df + direction U f)) (shift Q g)

theorem Developed.const (h : Lead A x dx b) : Developed A (C x) (C dx) (C b) := by
  intro P Q U _
  have v : direction U (C x) = 0 := by simp [direction]
  rw [v,add_zero,shift_C,shift_C,shift_C]
  exact Expansion.constant h

theorem Developed.variable' (A : Arc p) (i : Fin 2) :
    Developed A (MvPolynomial.X i) 0 (MvPolynomial.X i) := by
  intro P Q U h
  have v : direction U (MvPolynomial.X i) = C (U i) := by
    simp only [direction,pderiv_X,Pi.single_apply]
    simp [mul_ite]
  rw [v,zero_add,shift_X,shift_C,shift_X]
  have a := (Expansion.variable' A i).add (Expansion.constant (h i))
  rwa [zero_add] at a

theorem Developed.add (h : Developed A f df g) (l : Developed A r dr s) :
    Developed A (f+r) (df+dr) (g+s) := by
  intro P Q U k
  have a : direction U (f+r) = direction U f + direction U r := by
    simp [direction,mul_add,sum_add_distrib]
  rw [a,add_add_add_comm df dr,map_add,map_add,map_add (shift Q)]
  exact (h P Q U k).add (l P Q U k)

theorem Developed.mul (h : Developed A f df g) (l : Developed A r dr s) :
    Developed A (f*r) (f*dr+r*df) (g*s) := by
  intro P Q U k
  rw [direction_mul,add_add_add_comm,← mul_add,← mul_add,map_mul,map_add,map_mul,map_mul,map_mul]
  exact (h P Q U k).mul (l P Q U k)

theorem Developed.expand (h : Developed A f df g) : Expansion A f df g := by
  have k := h (0,0) (0,0) 0 (fun i => by fin_cases i <;> exact Lead.zero A)
  have t : direction 0 f = 0 := by simp [direction]
  rwa [t,add_zero,unshift,unshift,unshift] at k

end
end EPI.Incidence.Coble.Normal
