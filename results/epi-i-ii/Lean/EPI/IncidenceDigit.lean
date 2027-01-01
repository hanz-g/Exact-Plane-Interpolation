import EPI.IncidenceTerms
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A constant lift of a residue inverse suffices for a digit contraction and also for uniqueness. No division in the base ring is needed. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix

variable {ι R S : Type*} [CommRing R] [CommRing S] {p q : R}
  {x y : ι → R} {s : ι → S} {f : R →+* S}

def Van (q : R) (x : ι → R) : Prop := ∀ i, q ∣ x i

structure Complete (p : R) : Prop where
  sep : ∀ z : R, (∀ n : ℕ, p^n ∣ z) → z = 0
  lift : ∀ u : ℕ → R, (∀ n, p^n ∣ u (n+1) - u n) →
    ∃ l, ∀ n, p^n ∣ l - u n

def Modulus (p : R) (f : R →+* S) := ∀ z, f z = 0 ↔ p ∣ z

theorem Modulus.same (a : Modulus p f) (h : Van p (x-y)) : f ∘ x = f ∘ y := by
  funext i
  exact sub_eq_zero.mp ((map_sub f (x i) (y i)).symm.trans ((a _).mpr (h i)))

theorem Modulus.zero (a : Modulus p f) (h : f ∘ x = 0) : Van p x :=
  fun i => (a _).mp (congrFun h i)

theorem Van.weaken (a : Van q x) (b : p ∣ q) : Van p x :=
  fun i => dvd_trans b (a i)

theorem Van.neg (a : Van q x) : Van q (-x) := fun i => dvd_neg.mpr (a i)

theorem Van.shift (a : Van q x) (b : Van q y) : Van q (x-y) :=
  fun i => dvd_sub (a i) (b i)

theorem Van.chain {z : ι → R} (a : Van q (x-y)) (b : Van q (y-z)) : Van q (x-z) := by
  rw [← sub_add_sub_cancel x y z]
  exact fun i => dvd_add (a i) (b i)

variable [Fintype ι]

theorem Van.matrix (h : Van q x) (A : Matrix ι ι R) : Van q (A *ᵥ x) :=
  fun i => dvd_sum fun j _ => dvd_mul_of_dvd_right (h j) (A i j)

theorem Van.improve (h : Van q x) (a : Modulus p f) {A : Matrix ι ι R}
    (l : A.map f = 0) : Van (p*q) (A *ᵥ x) := by
  intro i
  apply dvd_sum
  intro j _
  exact mul_dvd_mul ((a _).mp (congrFun (congrFun l i) j)) (h j)

variable [DecidableEq ι] {F : Equations ι} {B : Matrix ι ι R}

theorem Van.evaluate (a : Van q (x-y)) (F : Equations ι) :
    Van q (value F x - value F y) := by
  rw [← slope_mul]
  exact a.matrix _

structure Chart (p : R) (f : R →+* S) (F : Equations ι)
    (s : ι → S) (B : Matrix ι ι R) : Prop where
  mod : Modulus p f
  inverse : slope F s s * B.map f = 1

namespace Chart

theorem error (h : Chart p f F s B) (u : f ∘ x = s) (v : f ∘ y = s) :
    (1 - slope F x y * B).map f = 0 := by
  rw [Matrix.map_sub _ (map_sub f),Matrix.map_one _ (map_zero f) (map_one f),
    Matrix.map_mul,slope_map,u,v,h.inverse,sub_self]

theorem error' (h : Chart p f F s B) (u : f ∘ x = s) (v : f ∘ y = s) :
    (1 - B * slope F x y).map f = 0 := by
  rw [Matrix.map_sub _ (map_sub f),Matrix.map_one _ (map_zero f) (map_one f),
    Matrix.map_mul,slope_map,u,v,mul_eq_one_comm.mp h.inverse,sub_self]

/-- The diagonal differential, and even every mixed slope in the
same residue class, has trivial kernel. -/
theorem regular (h : Chart p f F s B) (c : Complete p)
    {x y : ι → R} (a : f ∘ x = s) (b : f ∘ y = s)
    {u : ι → R} (v : slope F x y *ᵥ u = 0) : u = 0 := by
  have step : (1-B*slope F x y) *ᵥ u = u := by
    rw [sub_mulVec,one_mulVec,← mulVec_mulVec,v,mulVec_zero,sub_zero]
  have improve : ∀ n : ℕ, Van (p^n) u := by
    intro n
    induction n with
    | zero => simp [Van]
    | succ n k =>
      have d := k.improve h.mod (h.error' a b)
      rwa [step,← pow_succ'] at d
  exact funext fun i => c.sep (u i) fun n => improve n i

theorem injective (h : Chart p f F s B) (c : Complete p)
    (u : f ∘ x = s) (v : f ∘ y = s) (e : value F x = value F y) : x = y := by
  exact sub_eq_zero.mp (h.regular c u v ((slope_mul F x y).trans (sub_eq_zero.mpr e)))

end Chart

end
end EPI.Incidence
