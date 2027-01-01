import EPI.FastCurveOrders

/-! The affine chart denominator is invertible at each of the eighteen old branches. In particular the residual order test is independent of adding a multiple of j. -/
namespace EPI.Incidence.Coble.FastCurve
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}
variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {v' : Ten → L × L} {f' p' j' : R L} {a' : Div}
variable {b₀ : ℕ} {c₀ : K} {c' : L} {p₁ : L × L}

theorem chart_at [CharZero K] (e : FieldOfDefinition →+* K) (z : Pairs) :
    eval (spot (point e) z) (V (point e) 0) ≠ 0 := by
  let i := indexOf z.1
  let v := spot (point e) z
  have p : Parallel (Image.atPair (point e) v) (pointOn (point e) i) := by
    rw [actual_node,ordered_index]
    exact parameter_mark (opens e) (point_solves e) (some z.1,z.2)
  have k : v ≠ 0 := branch_nonzero (opens e) (some z.1,z.2)
  have l := atPair_ne (opens e) (point_solves e) k
  have q : eval v (V (point e) 0) = Image.atPair (point e) v 0 :=
    congrFun (V_eval (point e) (v 0) (v 1)) 0
  intro s
  have a : Image.atPair (point e) v 0 = 0 := q.symm.trans s
  apply l
  funext m
  have y := p m 0
  rw [a,zero_mul] at y
  exact (mul_eq_zero.mp y).resolve_right (chart e i)

theorem chart_factor [CharZero K] (e : FieldOfDefinition →+* K) (z : Pairs) :
    ¬ linear (point e) z ∣ V (point e) 0 := by
  intro h
  have b := map_dvd (eval (spot (point e) z)) h
  rw [Cusp.linear,vanish_self,zero_dvd_iff] at b
  exact chart_at e z b

theorem change_degree [CharZero K] (e : FieldOfDefinition →+* K) (z : Pairs)
    {G : H 3 K} (h : F.IsHomogeneous d) (g : G.IsHomogeneous m)
    (k : atNode (point e) (affine F) = atNode (point e) (affine G))
    (r : linear (point e) z ^ n ∣ pull (point e) G) :
    linear (point e) z ^ n ∣ pull (point e) F := by
  let x := point e
  have b : V x 0 ^ m * pull x F = V x 0 ^ d * pull x G := by
    apply inc_inj
    rw [map_mul,map_mul,map_pow,map_pow,← affine_formula x h,← affine_formula x g,
      mul_left_comm,show atNode x (affine F) = atNode x (affine G) from k]
  have a := ((Cusp.prime x z).irreducible.isRelPrime_iff_not_dvd.mpr (chart_factor e z))
  exact a.pow_right.pow_left.dvd_of_dvd_mul_left (by rw [b]; exact dvd_mul_of_dvd_right r _)

end
end EPI.Incidence.Coble.FastCurve
