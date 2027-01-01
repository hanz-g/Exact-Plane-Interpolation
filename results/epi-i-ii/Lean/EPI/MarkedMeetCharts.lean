import EPI.MarkedMeetOne

/-! The unique marked crossing gives a nonzero Jacobian in every chart containing the point. Neither a point at infinity nor a point on any exceptional divisor contributes. -/
namespace EPI.Incidence.Coble.MarkedMeet
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup
open EPI.Incidence.Coble.FastSmooth
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module EPI.Leading
open EPI.Incidence.Coble.Torsion
variable {K T : Type*} [Field K] [CommRing T] [Algebra K T]
variable {U V : Submodule K T} {g x r : T}
variable {a b c : Div} {v : Ten → K × K} {f j l m : R K} {z : Fin 2 → K}

open Image
variable {p : K × K} {i : Fin 2} {m₀ n₀ : ℕ} {k : Ten} {w : Fin 2 → K}

theorem push_tangent (b : f ∈ markedIdeal p ^ m₀) (c : j ∈ markedIdeal p ^ n₀)
    (r : w 0 ≠ 0) (u : eval w (strict p i m₀ f) = 0) (v : eval w (strict p i n₀ j) = 0)
    (h : FastSmooth.Tangent w (strict p i m₀ f) (strict p i n₀ j)) :
    FastSmooth.Tangent (source p i w) f j := by
  intro k l
  obtain ⟨y,hy⟩ := push_onto i r (Pi.single k 1)
  obtain ⟨x,hx⟩ := push_onto i r (Pi.single l 1)
  rw [← diff_at_basis,← diff_at_basis,← diff_at_basis,← diff_at_basis,
    ← hy,← hx,strict_diff i _ y c v,strict_diff i _ x b u,strict_diff i _ x c v,
    strict_diff i _ y b u]
  linear_combination w 0 ^ n₀ * w 0 ^ m₀ * minor h y x

structure Single (v : Ten → K × K) (a b : Div) (f j : R K) (z : Fin 2 → K) : Prop where
  cross : Crossing v f j z
  only : ∀ P : Spot v, value P a f = 0 → value P b j = 0 → P = .ordinary z cross.1

theorem Single.chart (h : Single v a b f j z) (p : Actual v a f) (q : Actual v b j)
    (l : Over v k i w)
    (u : eval w (strict (v k) i (ordersOf a k) f) = 0)
    (t : eval w (strict (v k) i (ordersOf b k) j) = 0) :
    w 0 ≠ 0 ∧ source (v k) i w = z ∧
    ¬ FastSmooth.Tangent w (strict (v k) i (ordersOf a k) f) (strict (v k) i (ordersOf b k) j) := by
  have e := (p.order k).1
  have d := (q.order k).1
  have r : w 0 ≠ 0 := by
    intro s
    rw [exceptional_value _ e s] at u
    rw [exceptional_value _ d s] at t
    have y := h.only (.above k (ray i (w 1)) ⟨i,by simp [PlaneBlowup.ray]⟩) u t
    contradiction
  have o : ∀ t, source (v k) i w ≠ markCoordinate (v t) := by
    intro t
    by_cases b : t = k
    · subst t; exact source_outside _ _ r
    exact l t b
  have y := h.only (.ordinary _ o)
    (show eval _ f = 0 by rw [strict_value _ _ e,u,mul_zero])
    (show eval _ j = 0 by rw [strict_value _ _ d,t,mul_zero])
  have x : source (v k) i w = z := by cases y;rfl
  exact ⟨r,x,fun a => h.cross.2.2.2 (x ▸ push_tangent e d r u t a)⟩

end
end EPI.Incidence.Coble.MarkedMeet
