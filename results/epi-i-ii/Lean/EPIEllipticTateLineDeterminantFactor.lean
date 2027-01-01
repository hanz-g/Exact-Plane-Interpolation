import EPIEllipticTateLineDifferentOrbits

/-! A scalar of residual degree at least one is divisible by the determinant if it vanishes at both translates. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}

variable [IsUltrametricDist K]

variable {F G : Kˣ → K}

variable {p z : Kˣ}


def detWeight (q p : Kˣ) : Kˣ := -(p/q)⁻¹ * -p⁻¹

theorem Represents.det_factor (f : Represents (sq_lt hq) b (d+2) F)
    (hd : 0 < d) (hp : cl q p ≠ 1) (h₂ : (2:K) ≠ 0) (h : F p = 0) (k : F (p/q) = 0) :
    ∃ G, Represents (sq_lt hq) (b/detWeight q p) d G ∧ ∀ z, F z = det q p z * G z := by
  obtain ⟨r,hr,e⟩ := det_formula hq hp h₂
  let a := b/detWeight q p
  have t : b = a * -(p/q)⁻¹ * -p⁻¹ := by rw [mul_assoc];exact (div_mul_cancel b _).symm
  rw [t] at f
  obtain ⟨H,u,v⟩ := f.factor (d:=d+1) (by omega) h
  rw [v] at k
  have s := (mul_eq_zero.mp k).resolve_right (mt (theta_zero (sq_lt hq) p (p/q)).mp
    (two_orbits hq p))
  obtain ⟨J,y,j⟩ := u.factor hd s
  refine ⟨_,y.smul r⁻¹,fun z => ?_⟩
  rw [v,j,e]
  calc
    _ = (r*r⁻¹) * (J z * theta (q^2) (p/q) z * theta (q^2) p z) := by rw [mul_inv_cancel₀ hr,one_mul]
    _ = _ := by ring

theorem divide_step (hq : ‖(q : K)‖ < 1) (hp : cl q p ≠ 1) (h₂ : (2:K) ≠ 0)
    (f : Represents (sq_lt hq) b d F) (g : Represents (sq_lt hq) c d G)
    (a : Kˣ) (k : ℤ)
    (h : ∀ z, det q p (q*z) * F (q*z) = ↑(a*z^k) * (det q p z * G z)) :
    ∀ z, F (q*z) = ↑((a/(-p))*z^(k+1)) * G z := by
  obtain ⟨s,hs⟩ := det_away hq hp h₂
  have y := (g.mono (k+1)).smul (↑(a/(-p)) : K)
  have w : (fun z => F (q*z)) = fun z => ↑(a/(-p)) * (↑(z^(k+1)) * G z) := by
    apply (f.dilate q).equiv (s:=s) y
    intro z hz
    have m := h z
    rw [det_step,mul_right_comm _ (det q p z),mul_left_comm _ (det q p z),mul_comm (det q p z)] at m
    have u := mul_right_cancel₀ (hs z hz) m
    apply (Units.mul_right_inj (-p*z⁻¹)).mp
    rw [u,← mul_assoc,← mul_assoc,← Units.val_mul,← Units.val_mul]
    rw [show -p*z⁻¹*(a/(-p))*z^(k+1) = a*z^k by
      rw [zpow_add,zpow_one]
      calc
        _ = (-p * (a/(-p))) * (z⁻¹*z) * z^k := by ac_rfl
        _ = _ := by rw [mul_div_cancel,inv_mul_cancel,mul_one]]
  intro z
  rw [Units.val_mul,mul_assoc]
  exact congrFun w z

end
end EPI.Elliptic.TateLine
