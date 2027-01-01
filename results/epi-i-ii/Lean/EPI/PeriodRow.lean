import EPI.PeriodMillion
import EPI.PeriodTorsion

/-! Either sign in the effective resonance equation maps to the tested residue ring. This rules out every bounded exponent from §10.4 for the specified sample. -/
namespace EPI.Period
noncomputable section
set_option autoImplicit false
/-- Eliminate the sign and the choice of square root simultaneously. The
alphabet consists of two elements that will be x² and its inverse. -/
def Test {R : Type*} [CommRing R] (a b : R) (j A : ℕ) :=
  2+(a^j+b^j) = (A:R)*(a+b)^2 ∨ 2-(a^j+b^j) = (A:R)*(a+b)^2

variable {S K L : Type*} [CommRing S] [Field K] [Field L]
  {x y : S} {w : K} {j n A : ℕ}

theorem Test.map {R : Type*} [CommRing R] (h : Test x y j A) (f : S →+* R) :
    Test (f x) (f y) j A := by
  unfold Test at h ⊢
  rcases h with h|h
  · left
    simpa [map_ofNat] using congrArg f h
  right
  simpa [map_ofNat] using congrArg f h

theorem Test.pull (f : S →+* K) (b : Function.Injective f) (h : Test (f x) (f y) j A) :
    Test x y j A := by
  rcases h with h|h
  · left
    apply b
    simpa [map_ofNat] using h
  right
  apply b
  simpa [map_ofNat] using h

def xi (w : K) := w^2+w⁻¹^2
def Row (w : K) (j A : ℕ) := Test (w^2) (w⁻¹^2) j A

theorem Row.inverse (h : Row w j A) : Row w⁻¹ j A := by
  simpa only [Row,Test,inv_inv,add_comm (w⁻¹^2) (w^2),add_comm ((w⁻¹^2)^j) ((w^2)^j)] using h

theorem Row.map (h : Row w j A) (f : K →+* L) : Row (f w) j A := by
  simpa only [map_pow,map_inv₀,Row] using Test.map h f

/-- A putative singular double run only requires these two bounds on A. -/
def Exceptional (w : K) (n j : ℕ) :=
  ∃ A : ℕ, n ≤ A ∧ 4*A ≤ (n+1)^2 ∧ Row w j A

theorem Place.reduces (u : Place S K w) (h : Row w j A) :
    Test Residue.a Residue.b j A := by
  have z : Test (u.ι (u.x^2)) (u.ι (u.y^2)) j A := by
    rw [map_pow,map_pow,u.lift,u.inverse]
    exact h
  have g := (Test.pull _ u.inj z).map u.f
  rw [map_pow,map_pow,u.reduced,u.residue_inv] at g
  exact g

theorem Place.small (u : Place S K w) (l : 3 ≤ j) (b : j ≤ 1000000)
    (v : n ≤ 10*j) : ¬ Exceptional w n j := by
  rintro ⟨A,_,q,p⟩
  have t : n+1 ≤ 10000001 := by omega
  have k := Nat.pow_le_pow_left t 2
  have c : A ≤ Residue.cap := by unfold Residue.cap; omega
  have a := Residue.neq l b c
  exact (u.reduces p).elim a.1 a.2

end
end EPI.Period
