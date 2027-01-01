import EPI.FastSmoothOldWeights

/-! The finite-branch equation, including its zero leading coefficient, is a nonzero rescaling of the eleven-factor form. The pure second direction is never a root. -/
namespace EPI.Incidence.Coble.FastSmooth
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}
open EPI.Leading
variable {z : Fin 2 → K} {Z : Fin 2 → L} {j : R K} {j' : R L} {h : L}
variable {m : ℕ} {D : Fin (m+1) → H n K} {E : Fin (m+1) → H n L}
variable {t : K} {k : Fin n}
variable {x₀ : Point K} {r₀ w₁ : Levels → R K} {y₀ : Fin 2 → K}
variable {A₀ B₀ C₀ D₀ k₀ k₁ : K} {q₀ Q₀ : Bin K}
variable {w₂ g₂ : Levels → R L} {g₁ : Levels → R K}
variable {old moved : Ten → L × L} {S : Fin 3 → L}
variable {i₀ : Fin 2} {p₁ : K × K} {w₀ v₀ : Fin 2 → K}
variable {t₁ : Deformation π}
variable {k₁₀ : Ten}
variable {j₀ : Levels}
variable {s₀ : Data K} {s₁ : Data L} {i : Fin 2}
variable {H₀ : Bin K} {Y₀ : Fin 2 → Bin K}
variable {a₀ : Fin 9} {b₀ : Bool} {Y₁ : Bool → Fin 2 → Bin K}
open FastCurve
variable {α : Pairs}

theorem old_comparison (e : FieldOfDefinition →+* K) (s : Seed (point e) w₁ r₀)
    (j : Ten) (o : j ≠ 0) (a : Pairs) (n : t ≠ 0)
    (k : Factors (point e) (site (point e) j) (Cusp.linear (point e) a) Y₀)
    (b : Cusp.finite (point e) = Cusp.linear (point e) a * Q₀)
    (u : branchRay Y₀ (Cusp.spot (point e) a) = t • ray i (w₀ 1)) (w : w₀ 0 = 0)
    (l : eval (Cusp.spot (point e) a) (Image.V (point e) 0) ≠ 0) :
    let z := Cusp.spot (point e) a
    let v := eval z (Image.V (point e) 0)
    Comparison (oldLayer (site (point e) j) i w₁) w₀ r₀ z
      (v^2 * eval z Q₀) (eval z (axis K) * t) (eval z Q₀^2 / (v^4*t^2)) := by
  constructor
  intro r
  rw [oldLayer]
  split
  · next h =>
    subst r
    rw [map_mul,eval_X,w,zero_mul,mul_zero,seed_vanish s, mul_zero,zero_mul]
  next h =>
    have v : 0 < r.val := Nat.pos_of_ne_zero (by simpa using h)
    exact old_value (s.plane r) v (other_order (s.plane r).1 o) k b (Cusp.prime _ _).ne_zero
      (vanish_self _) u n w l

theorem old_fiber [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (s : Seed (point e) w₁ r₀) (l : Equation (point e) F) (a : Fin 9) (w : w₀ 0 = 0)
    (h : eval w₀ (strict (site (point e) (indexOf a)) i 2 (affine F)) = 0) :
    SimpleRight (fiberAt w₀ (oldLayer (site (point e) (indexOf a)) i w₁)) := by
  have g : affine F ∈ markedIdeal (site (point e) (indexOf a)) ^ 2 :=
    (mem_sections.mp (sextic_sections e l)).2 _
  rw [exceptional_value i g w] at h
  obtain ⟨b,Y,t,n,k,u⟩ := old_directions e l a (ray_ne _ _) h
  obtain ⟨Q,r,v⟩ := finite_simple (opens e) a b
  have f := chart_at e (a,b)
  have p := axis_spot (opens e) (a,b)
  have c := old_comparison e s (indexOf a) (index_ne a) (a,b) n k r u w f
  exact comparison_test e s c p (mul_ne_zero p n) (div_ne_zero (pow_ne_zero _ v)
    (mul_ne_zero (pow_ne_zero _ f) (pow_ne_zero _ n)))

theorem old_regular [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (s : Seed (point e) w₁ r₀) (l : Equation (point e) F) (j : Ten) (n : j ≠ 0) :
    OldTest (site (point e) j) (affine F) w₁ := by
  refine old_test s.base (coordinate_ne e j n) ((mem_sections.mp (sextic_sections e l)).2 j)
    (nondeg_of_split (split_polar e l j)) ?_
  obtain ⟨a,rfl⟩ := (cases_index j).resolve_left n
  exact fun _ _ w h => (old_fiber e s l a w h).simple

theorem Deformation.nine [CharZero K] [IsAlgClosed K] (t : Deformation π)
    (b : Actual t.marks fast t.fastCurve) (j : Ten) (n : j ≠ 0) :
    Near π (t.marks j) (ordersOf fast j) t.fastCurve :=
  t.others j n (b.order j).1 (old_regular t.e t.seed t.equation j n)

end
end EPI.Incidence.Coble.FastSmooth
