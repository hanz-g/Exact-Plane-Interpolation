import EPI.FastCurveEnds

/-! A degree bound for the inverse change. Nonzero leading traces force the prescribed number of lost multiplicities. -/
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
variable {S : Finset (Fin 9)} {δ : ℕ}
variable {i : Fin 9} {z : Pairs}
variable {W : Fin (m+1) → R K} {W' : Fin (m+1) → R L}
variable {b' : R L} {b₁ : R K}

variable {k : ℕ} {H₀ : H 3 K}
variable {Z : Fin (m+1) → R K} {α β : Seam.Rat K}

theorem nonzero_eval [Infinite K] (h : ∃ i, Z i ≠ 0) :
    ∃ a b : K, Bridge.atPair (C a) (C b)
      (Bridge.change (axis K) (-conic K) (polynomial Z)) ≠ 0 := by
  by_contra! t
  have y : Bridge.change (axis K) (-conic K) (polynomial Z) = 0 :=
    scalar_ext (fun a b => (t a b).trans (map_zero _).symm)
  have z := cancel_change (poly_hom Z) (axis K) (-conic K)
  rw [y,map_zero] at z
  have l := (mul_eq_zero.mp z.symm).resolve_left
    (fun e => pow_ne_zero (2*m) (axis_nonzero K) ((C_injective _ _) (e.trans (map_zero _).symm)))
  obtain ⟨i,r⟩ := h
  have k := coeff_poly Z i
  rw [l,AddMonoidAlgebra.coeff_zero] at k
  exact r k.symm

theorem changed_degree (t : ∀ i, (Z i).IsHomogeneous n) (a b : K) :
    (Bridge.atPair (C a) (C b)
      (Bridge.change (axis K) (-conic K) (polynomial Z))).IsHomogeneous (n+2*m) := by
  rw [pair_change,eval_poly]
  have l := (axis_form K).C_mul a
  have w := ((axis_form K).C_mul b).add ((conic_form K).neg.C_mul a)
  rw [mul_comm (C a)] at l
  rw [mul_comm (C b),mul_comm (C a)] at w
  apply IsHomogeneous.sum
  intro i _
  have v := ((t i).mul (l.pow i.rev.val)).mul (w.pow i.val)
  rwa [show n + 2*i.rev.val + 2*i.val = n+2*m by have := BiranII.rev_total i; omega] at v

theorem count [CharZero K] (e : FieldOfDefinition →+* K)
    (u : Aligned (point e) f) (h : Ends (point e) f W (2*(k+m)+δ))
    (l : ∀ i, Trace (point e) S δ (k+i.val) (W i) (Z i))
    (w : ∃ i, atNode (point e) (W i) ≠ 0) : 2*k+m ≤ S.card + 2*δ := by
  obtain ⟨a,b,z⟩ := nonzero_eval (Z:=Z) (w.imp fun i v => mt (l i).zero.mp v)
  have t := (changed_degree (Z:=Z) (fun i => (l i).1) a b).totalDegree_le
  obtain ⟨g,y⟩ := divisibility e u h l a b
  rw [y] at t z
  have v := left_ne_zero_of_mul z
  rw [totalDegree_mul_of_isDomain v (right_ne_zero_of_mul z),
    ((axis_form K).pow _).totalDegree v] at t
  omega

end
end EPI.Incidence.Coble.FastCurve
