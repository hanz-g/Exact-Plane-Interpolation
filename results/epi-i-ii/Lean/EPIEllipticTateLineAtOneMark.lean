import EPIEllipticTateLineDeterminantFactor
import EPIEllipticHomogeneousGradedPencil

/-! At a single point, keep the value on the entire cover together with a local series. Positive degree is sufficient for a multiplicative system. -/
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


structure Disc (hq : ‖(q : K)‖ < 1) (p : Kˣ) where
  sys : Homogeneous.System Kˣ ((Kˣ → K) × PowerSeries K)
  toRep : ∀ {b d F T}, sys.has b d (F,T) → Represents hq b d F
  exists_germ : ∀ {b d F}, Represents hq b d F → ∃ T, sys.has b d (F,T)
  unique : ∀ {b d F U V}, sys.has b d (F,U) → sys.has b d (F,V) → U = V
  value : ∀ {b d F T}, sys.has b d (F,T) → constantCoeff T = F p

namespace Disc

variable (J : Disc (sq_lt hq) p)

omit [IsUltrametricDist K] in
theorem vanishes {T : P₀} (e : J.sys.has b d (F,T)) (u : X ∣ T) : F p = 0 := by
  rw [← J.value e]
  exact X_dvd_iff.mp u

omit [IsUltrametricDist K] in
theorem mul_germ {T U : P₀} (f : J.sys.has b d (F,T)) (g : J.sys.has c e (G,U)) :
    J.sys.has (b*c) (d+e) (fun z => F z * G z,T*U) := J.sys.mul f g

omit [IsUltrametricDist K] in
theorem remove {δ T U : PowerSeries K}
    (t : J.sys.has (detWeight q p) 2 (det q p,δ))
    (f : J.sys.has b (d+2) (F,T)) (g : J.sys.has (b/detWeight q p) d (G,U))
    (w : ∀ z, F z = det q p z * G z) : T = δ * U := by
  have u := Disc.mul_germ (hq:=hq) J t g
  rw [mul_div_cancel,Nat.add_comm 2,← funext w] at u
  exact J.unique f u

end Disc

end
end EPI.Elliptic.TateLine
