import EPI.PolarRegular

/-! Finite sums of fixed vectors with scalar coefficients regular at
zero. This formulation also applies to the full polynomial algebra. -/
namespace EPI.Polar
open Matrix Module LinearMap
noncomputable section
set_option autoImplicit false

variable {J : Type*} [Fintype J] [DecidableEq J]

open Filter
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

variable {Z : Type*} [AddCommGroup Z] [Module K Z]

inductive Family : (K → V) → Prop where
  | fixed (v : V) : Family (fun _ => v)
  | add {u v} (hu : Family u) (hv : Family v) : Family (fun t => u t + v t)
  | scale {r : K → K} {v} (hr : Regular r) (hv : Family v) : Family (fun t => r t • v t)

namespace Family
variable {u v : K → V} {w : K → W}

theorem neg (h : Family u) : Family fun t => -u t := by
  simpa using scale (regular_const (-1:K)) h

theorem sub (h : Family u) (g : Family v) : Family fun t => u t - v t := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem map (h : Family u) (f : V →ₗ[K] W) : Family fun t => f (u t) := by
  induction h with
  | fixed v => exact fixed _
  | add _ _ p q => simp only [map_add];exact p.add q
  | scale r _ h => simp only [map_smul];exact scale r h

theorem test (h : Family u) (f : Dual K V) : Regular fun t => f (u t) := by
  induction h with
  | fixed v => exact regular_const _
  | add _ _ p q => simp only [map_add];exact p.add q
  | scale r _ h => simp only [map_smul,smul_eq_mul];exact r.mul h

theorem bilinear (h : Family u) (g : Family w) (f : V →ₗ[K] W →ₗ[K] Z) :
    Family fun t => f (u t) (w t) := by
  induction h with
  | fixed v => exact g.map (f v)
  | add _ _ p q => simp only [map_add];exact p.add q
  | scale r _ h => simp only [map_smul];exact scale r h

theorem sum {I : Type*} (s : Finset I) {x : K → I → V}
    (h : ∀ i, Family fun t => x t i) : Family fun t => ∑ i ∈ s, x t i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (fixed (K:=K) (0:V))
  | @insert i s hi ih => simp only [Finset.sum_insert hi];exact (h i).add ih

variable {A : Type*} [CommRing A] [Algebra K A] {p q : K → A}

theorem mul (h : Family p) (g : Family q) : Family fun t => p t * q t :=
  h.bilinear g (LinearMap.mul K A)

theorem pow (h : Family p) (m : ℕ) : Family fun t => p t ^ m := by
  induction m with
  | zero => simpa using (fixed (K:=K) (1:A))
  | succ m e => simpa only [pow_succ] using e.mul h

theorem alg {r : K → K} (h : Regular r) : Family fun t => algebraMap K A (r t) := by
  simpa only [Algebra.smul_def,mul_one] using scale h (fixed (1:A))

end Family



open Filter
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem Regular.sub {p q : K → K} (h : Regular p) (g : Regular q) :
    Regular (fun t => p t-q t) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

end
end EPI.Polar
