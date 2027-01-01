import EPIPaperICommonCoarseFourPivotBounds
import EPIPaperICommonInterpolationNormalization

/-! I, §7.5. A prescribed third jet in t and a single Bezout identity in its reciprocal give both entries. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
universe u
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
variable {R S V W : Type u} [CommRing R] [CommRing S] {d : ℕ}

section
/-! I, §7.5. A monic entry may have an arbitrary third jet at the mark and value one on the other pivot. -/
open Polynomial
variable {K : Type u} [Field K] {z : Fin 3 → K} {f g : K[X]} {N : ℕ}

theorem coprime_at {c : K} (a : f.eval c ≠ 0) :
    IsCoprime f (X - C c) :=
  ((irreducible_X_sub_C c).coprime_iff_not_dvd.mpr
    (fun h => a (dvd_iff_isRoot.mp h))).symm

theorem coprime_zero (a : f.eval 0 ≠ 0) : IsCoprime f X := by
  simpa using coprime_at a

theorem monic_at_two [Infinite K] {c : K} (hc : c ≠ 0) (hN : 4 ≤ N)
    (p : K[X]) :
    ∃ R : K[X], R.Monic ∧ R.natDegree = N ∧ R.eval c = 1 ∧ X^3 ∣ R - p := by
  let x : Bool → K := fun i => if i then c else 0
  let n : Bool → ℕ := fun i => if i then 1 else 3
  let a : Bool → K[X] := fun i => if i then 1 else p
  have w : Function.Injective x := by
    intro i j e
    cases i <;> cases j <;> simp_all [x,Ne.symm hc]
  obtain ⟨R,_,u,h,_,_,r⟩ := Interpolation.split_jets x n a (fun _ => 1) w
    (by intro i; cases i <;> decide) (by intro i;right;simp)
    (show (∑ i, n i) ≤ N by simpa [Fintype.sum_bool,n] using hN)
  have s : X-C c ∣ R-1 := by simpa [n,x,a] using (r true).1
  have q : (R-1).eval c = 0 := dvd_iff_isRoot.mp s
  exact ⟨R,u,h,by simpa [sub_eq_zero] using q,by simpa [n,x,a] using (r false).1⟩
end

section
/-! I, §7.5. Clear only products of units at the mark, and prescribe the third-order direction. -/
open Polynomial
variable {K : Type u} [Field K] {z : Fin 3 → K} {f g : K[X]} {N : ℕ}

def positivePart (z : Fin 3 → K) (a : Fin 3 → ℤ) : K[X] :=
  ∏ i, (X - C (z i)) ^ (a i).toNat

theorem part_zero (nz : ∀ i, z i ≠ 0) (a : Fin 3 → ℤ) :
    (positivePart z a).eval 0 ≠ 0 := by
  rw [positivePart,eval_prod]
  exact Finset.prod_ne_zero_iff.mpr (by intro i _;simp [nz i])

structure MarkedEntry (z : Fin 3 → K) (u v : Fin 3 → ℤ) (N : ℕ) (f : K[X]) : Prop where
  monic : f.Monic
  degree : f.natDegree = N
  pivot : f.eval (z 1) = 1
  jet : X^3 ∣ positivePart z (u-v) + positivePart z (v-u) * f

theorem marked_entry [Infinite K] (nz : ∀ i, z i ≠ 0) (hN : 4 ≤ N)
    (u v : Fin 3 → ℤ) : ∃ f : K[X], MarkedEntry z u v N f := by
  let a := positivePart z (u-v)
  let b := positivePart z (v-u)
  have e : IsCoprime b (X^3) := (coprime_zero (part_zero nz _)).pow_right
  obtain ⟨r,s,h⟩ := e
  obtain ⟨p,m,d,l,t⟩ := monic_at_two (nz 1) hN (-(a*r))
  refine ⟨p,m,d,l,?_⟩
  change X^3 ∣ a + b*p
  rw [show a + b*p = b * (p - -(a*r)) + (s*a)*X^3 by
        linear_combination -a*h]
  exact dvd_add (dvd_mul_of_dvd_right t _) (dvd_mul_left _ _)
end

section
/-! I, §7.5. The reversed entry is a unit at the two branches where the second row is the pivot. -/
open Polynomial
variable {K : Type u} [Field K] {z : Fin 3 → K} {f g : K[X]} {N : ℕ}
variable {u v : Fin 3 → ℤ}

/-- The two initial branches have a simple zero in the reciprocal
coordinate. The two opposite branches require a truncated inverse. -/
def leftZeros (z : Fin 3 → K) : K[X] :=
  (X - C (z 0)⁻¹) * (X - C (z 2)⁻¹)

def rightZeros (z : Fin 3 → K) : K[X] := X * (X - C (z 1)⁻¹)

theorem MarkedEntry.reflect_zero (p : MarkedEntry z u v N f) :
    (reflect N f).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero,coeff_reflect,revAt_zero,← p.degree]
  exact p.monic.leadingCoeff

theorem MarkedEntry.reflect_at (p : MarkedEntry z u v N f) (nz : z 1 ≠ 0) :
    (reflect N f).eval (z 1)⁻¹ ≠ 0 := by
  let := invertibleOfNonzero nz
  have h := eval₂_reflect_eq_zero_iff (RingHom.id K) (z 1) N f p.degree.le
  simpa only [eval₂_id,invOf_eq_inv,p.pivot,one_ne_zero,iff_false] using h

theorem MarkedEntry.coprime (p : MarkedEntry z u v N f) (nz : ∀ i, z i ≠ 0)
    (inj : Function.Injective z) :
    IsCoprime (reflect N f * leftZeros z) (rightZeros z) := by
  apply IsCoprime.mul_right
  · apply coprime_zero
    simp [p.reflect_zero,leftZeros,nz]
  apply coprime_at
  have a := inj.ne (show (1:Fin 3) ≠ 0 by decide)
  have b := inj.ne (show (1:Fin 3) ≠ 2 by decide)
  simp [leftZeros,p.reflect_at (nz 1),sub_eq_zero,a,b]
end

section
/-! I, §7.5. A single Bezout identity gives all orders of correction at the two opposite branches. -/
open Polynomial
variable {K : Type u} [Field K] {z : Fin 3 → K} {f g : K[X]} {N : ℕ}
variable {u v : Fin 3 → ℤ}

/-- Two polynomials determine the matrix on the punctured line.
The first is in the finite coordinate and the second in its reciprocal. -/
structure PivotPolys (z : Fin 3 → K) (u v : Fin 3 → ℤ) (N l : ℕ) where
  entry : K[X]
  other : K[X]
  marked : MarkedEntry z u v N entry
  left : leftZeros z ∣ other
  cancellation : rightZeros z ^ l ∣ 1 + reflect N entry * other

theorem choose_pivots [Infinite K] (nz : ∀ i, z i ≠ 0) (inj : Function.Injective z)
    (hN : 4 ≤ N) (u v : Fin 3 → ℤ) (l : ℕ) :
    Nonempty (PivotPolys z u v N l) := by
  obtain ⟨R,p⟩ := marked_entry nz hN u v
  obtain ⟨g,h,b⟩ := (p.coprime nz inj).pow_right (n:=l)
  refine ⟨R,leftZeros z * -g,p,dvd_mul_right _ _,h,?_⟩
  linear_combination -b
end

end
end EPI.FastChain.Coarse
