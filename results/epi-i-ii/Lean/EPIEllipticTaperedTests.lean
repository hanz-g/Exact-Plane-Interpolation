import EPIEllipticCheckedTruncation

/-! Each slow row only needs to reach the larger of its jet length and the degree bound on its graded line. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Image EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.Normal
variable {K : Type*} [Field K]

open EPI.Mixed Filter Topology
open EPI.Tail (r α β root_bounds)

open PowerSeries Module
variable {D : Coble.Div} {A : Powers} {z : ℚ}

variable {n o : ℕ} {L : ℕ → ℤ} {S : Type*} [Field S]

def taper (D : Coble.Div) (A : Powers) (z : ℚ) (n o j : ℕ) : ℤ :=
  max (rows A.a z o j) ((n:ℤ)-(numbers D).x+1-j)

theorem taper_stair (h : Contact A z) (D : Coble.Div) (n o : ℕ) :
    Stair n (taper D A z n o) := by
  have u := (rows_gentle (by linarith only [h.lower]) h.upper.le n o A.a).stair
  intro i p j q
  have := u i p j q
  unfold taper
  omega

theorem taper_degree (D : Coble.Div) (A : Powers) (z : ℚ) (n o : ℕ) :
    ∀ j ≤ n, pair (D-(j:ℤ) • slow) slow < taper D A z n o (n-j) := by
  intro j h
  have g := FastCurve.numbers
  simp only [Prod.mk.injEq,EPI.Incidence.Coble.norm] at g
  rw [sub_eq_add_neg,pair_add,pair_neg,pair_scale,g.2.2.2.1]
  unfold taper EPI.Mixed.numbers
  simp only [mul_neg,mul_one]
  omega

def readSteps (n : ℕ) (L : ℕ → ℤ) : Rows S n →ₗ[S] (Index n L → S) :=
  readJet L LinearMap.id

theorem readSteps_eq (x : Rows S n) (y : Index n L) :
    readSteps n L x y = coeff y.2.val (x y.1) := rfl

theorem LocalChange.steps {v g : PowerSeries (PowerSeries S)}
    (w : LocalChange v g) (s : Stair n L) {x : Rows S n}
    (h : readSteps n L (pullFrame n v g x) = 0)
    (i : Fin (n+1)) (k : ℕ) (t : (k:ℤ) < L (n-i.val)) : coeff k (x i) = 0 := by
  have f : FlatJet n L (combineRows n (chartEntry v g) (fromTop x)) := by
    intro j a u b
    exact congrFun h ⟨⟨j,by omega⟩,⟨u,Int.lt_toNat.mpr b⟩⟩
  have d := ((w.frame n).invariant s).mp f (n-i.val) (by omega) k t
  unfold fromTop at d
  rwa [show (⟨n-(n-i.val),by omega⟩ : Fin (n+1)) = i from Fin.ext (by simp; omega)] at d

end
end EPI.Elliptic
