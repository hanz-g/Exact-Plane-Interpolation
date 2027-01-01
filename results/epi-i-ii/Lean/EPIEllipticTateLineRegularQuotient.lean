import EPIEllipticTateLineOneDiscPencil

/-! The scalar orders and the simple determinant suffice for a regular family, on the same formal disc, of residual degree 2N-n. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}

variable [IsUltrametricDist K]

variable {F G : Kˣ → K}

variable {p z : Kˣ}

open PowerSeries
local notation "P₀" => PowerSeries K

open Homogeneous
variable {n N : ℕ} {l r L R δ : PowerSeries K}
  {v : Fin (n+1) → Kˣ → K} {T : Fin (n+1) → PowerSeries K}
  {J : Disc (sq_lt hq) p}


def residualWeight (q p a : Kˣ) (N n i : ℕ) :=
  weight q a N i / detWeight q p ^ n

theorem Columns.regular (c : Columns (hq:=hq) J l r L R)
    (hp : cl q p ≠ 1) (h₂ : (2:K) ≠ 0) (d : n < 2*N)
    (g : Inputs hq p a N v) (t : l*R-r*L ∣ X)
    (h : ∀ i, J.sys.has (inputWeight q p a N i.val) (2*N) (v i,T i))
    {u : ℕ → ℕ} (f : Scalar.test X 1 u T) :
    ∃ (G : Fin (n+1) → Kˣ → K) (V : Fin (n+1) → P₀),
      (∀ i, J.sys.has (residualWeight q p a N n i.val) (2*N-n) (G i,V i)) ∧
      (∀ i z, numerator q p v i z = det q p z^n * G i z) ∧
      ∀ i, changeBasis L R (-l) (-r) T i = (l*R-r*L)^n * V i := by
  have e : l*R-r*L ≠ 0 := by
    intro z
    rw [z,zero_dvd_iff] at t
    exact X_ne_zero t
  have w := c.change g.positive h
  rw [show 2*N+n = 2*N-n + 2*n by omega] at w
  exact J.divide_power (hq:=hq) c.determinant e t hp h₂ (by omega) n
    w g.paired (numerator_order f c.agree.1 c.agree.2)

theorem Columns.inverse (c : Columns (hq:=hq) J l r L R)
    (hp : cl q p ≠ 1) (h₂ : (2:K) ≠ 0) (d : n < 2*N)
    (g : Inputs hq p a N v) (t : l*R-r*L ∣ X)
    (h : ∀ i, J.sys.has (inputWeight q p a N i.val) (2*N) (v i,T i))
    {u : ℕ → ℕ} (f : Scalar.test X 1 u T) :
    ∃ (G : Fin (n+1) → Kˣ → K) (V : Fin (n+1) → P₀) (A : Fin (n+1) → ℤ → K),
      (∀ i, J.sys.has (residualWeight q p a N n i.val) (2*N-n) (G i,V i)) ∧
      (∀ i, Expansion (sq_lt hq) (residualWeight q p a N n i.val) (2*N-n) (G i) (A i)) ∧
      Mirrored q (p^n/a) ((n:ℤ)-N) A ∧
      (∀ i, changeBasis L R (-l) (-r) T i = (l*R-r*L)^n * V i) ∧
      (A = 0 → v = 0) := by
  obtain ⟨G,V,hg,w,j⟩ := c.regular hp h₂ d g t h f
  obtain ⟨A,ha,e⟩ := g.mirrored hp h₂ (fun i => J.toRep (hg i)) w
  refine ⟨G,V,A,hg,ha,e,j,?_⟩
  intro k
  apply g.recover hp h₂
  funext i z
  have u : A i = 0 := congrFun k i
  rw [w,(ha i).trivial u]
  exact mul_zero _

end
end EPI.Elliptic.TateLine
