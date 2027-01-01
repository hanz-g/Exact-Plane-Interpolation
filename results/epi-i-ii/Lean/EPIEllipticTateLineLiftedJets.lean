import EPIEllipticTateLineRegularQuotient
import EPIEllipticHomogeneousScalarJetBound

/-! The inverse sends a scalar null vector to a mirrored binary vector with the prescribed jet orders and detects zero. The second fibre coordinate can be singular. -/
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

variable {s : ℕ → ℤ} {x y : PowerSeries (PowerSeries K)}


theorem Columns.lifted (c : Columns (hq:=hq) J l r L R)
    (hp : cl q p ≠ 1) (h₂ : (2:K) ≠ 0) (d : n < 2*N)
    (g : Inputs hq p a N v) (t : l*R-r*L ∣ X)
    (h : ∀ i, J.sys.has (inputWeight q p a N i.val) (2*N) (v i,T i))
    (b : Stair n s) (f : Scalar.test X 1 (fun i => (s (n-i)).toNat) T)
    (o : constantCoeff (constantCoeff (C l*x+C r*y)) = 0) :
    ∃ (G : Fin (n+1) → Kˣ → K) (V : Fin (n+1) → P₀) (A : Fin (n+1) → ℤ → K),
      (∀ i, J.sys.has (residualWeight q p a N n i.val) (2*N-n) (G i,V i)) ∧
      (∀ i, Expansion (sq_lt hq) (residualWeight q p a N n i.val) (2*N-n) (G i) (A i)) ∧
      Mirrored q (p^n/a) ((n:ℤ)-N) A ∧
      FlatJet n s (fun i => coeff i (form C V x y)) ∧ (A = 0 → v = 0) := by
  obtain ⟨G,V,A,hg,ha,rev,j,k⟩ := c.inverse hp h₂ d g t h f
  exact ⟨G,V,A,hg,ha,rev,Homogeneous.jets b f t c.agree.1 c.agree.2 j x y o,k⟩

end
end EPI.Elliptic.TateLine
