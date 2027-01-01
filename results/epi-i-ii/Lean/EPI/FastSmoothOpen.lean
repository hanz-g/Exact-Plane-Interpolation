import EPI.FastSmoothTest

/-! Away from the ten marked images the normalization parameter avoids the two distinguished ends and the other eighteen branches. -/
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

theorem no_branch [CharZero K] (e : FieldOfDefinition →+* K) (l : ¬ OnMark (point e) P)
    (a : Parallel P (Image.atPair (point e) z)) (b : z ≠ 0) (j : Branch) :
    wedge z (branch (point e) j) ≠ 0 := by
  intro h
  refine l ⟨j.1,a.trans (atPair_ne (opens e) (point_solves e) b) ?_⟩
  exact (mark_fiber (opens e) (point_solves e) b j.1).mpr ⟨j.2,parallel_pair.mpr h⟩

theorem ordinary_param [CharZero K] (e : FieldOfDefinition →+* K) (l : ¬ OnMark (point e) P)
    (a : Parallel P (Image.atPair (point e) z)) (b : z ≠ 0) :
    eval z (axis K) ≠ 0 ∧ eval z (Cusp.finite (point e)) ≠ 0 := by
  have u := no_branch e l a b
  constructor
  · have i := u (none,false)
    have j := u (none,true)
    simp [branch,wedge] at i j
    simpa only [axis,map_mul,eval_X] using mul_ne_zero i j
  rw [← product_linear,map_prod]
  apply prod_ne_zero_iff.mpr
  intro i _
  rw [Cusp.linear,vanishing]
  exact u _

def sheets (W : Levels → R K) : Levels → H 3 K :=
  fun i => ValuedArc.form (6*i.val+1) (W i)

theorem sheet_trace (l : Planar x₀ d q q₀) :
    Cusp.finite x₀ * pull x₀ (ValuedArc.form (6*d+1) q) =
      axis K * (Cusp.finite x₀ ^ 2)^d * q₀ := by
  obtain ⟨_,F,u,rfl,e⟩ := l
  rwa [recover_form u]

theorem sheet_zero (l : w₁ 0 = X 0) : sheets w₁ 0 = X 1 := by
  have t := recover_form (isHomogeneous_X K (1 : Fin 3))
  rw [sheets,l]
  simpa [affine] using t

theorem compare_sheets (s : Seed x₀ w₁ r₀) (l : P = t • Image.atPair x₀ z) :
    Comparison (sheets w₁) P r₀ z (eval z (Cusp.finite x₀))
      (t * eval z (axis K)) (t^6 * eval z (Cusp.finite x₀)^2) := by
  constructor
  intro i
  have h := congrArg (eval z) (sheet_trace (s.plane i))
  simp only [map_mul,pull_at,map_pow] at h
  rw [sheets,l,(form_degree ..).eval_smul,pow_add,pow_mul,pow_one,mul_pow]
  linear_combination (t^6)^i.val*t * h

theorem ordinary [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (s : Seed (point e) w₁ r₀) (l : Equation (point e) F) (h : ¬ OnMark (point e) P)
    (p : P ≠ 0) (a : eval P F = 0) : SimpleRight (fiberAt P (sheets w₁)) := by
  obtain ⟨z,b,q⟩ := l.surjective (opens e) (point_solves e) a
  obtain ⟨i,j⟩ := ordinary_param e h q b
  obtain ⟨t,g⟩ := q.scale (atPair_ne (opens e) (point_solves e) b)
  have n : t ≠ 0 := fun r => p (by rw [g,r,zero_smul])
  exact comparison_test e s (compare_sheets s g) i (mul_ne_zero n i)
    (mul_ne_zero (pow_ne_zero _ n) (pow_ne_zero _ j))

end
end EPI.Incidence.Coble.FastSmooth
