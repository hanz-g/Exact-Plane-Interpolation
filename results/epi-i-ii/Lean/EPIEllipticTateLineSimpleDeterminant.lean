import EPIEllipticTateLineThetaParameter

/-! The determinant in the actual Taylor system is a parameter. The other factor is checked by its value alone. -/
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

open Homogeneous
variable {n N : ℕ} {l r L R δ : PowerSeries K}
  {v : Fin (n+1) → Kˣ → K} {T : Fin (n+1) → PowerSeries K}
  {J : Disc (sq_lt hq) p}

variable {s : ℕ → ℤ} {x y : PowerSeries (PowerSeries K)}

variable [CharZero K] {m : ℤ}

theorem Columns.simple (c : Columns (hq:=hq) (canonical (sq_lt hq) p m) l r L R)
    (hp : cl q p ≠ 1) (hm : m ≠ 0) : l*R-r*L ∣ X := by
  let J := canonical (sq_lt hq) p m
  obtain ⟨a,ha,e⟩ := det_formula hq hp (by norm_num)
  obtain ⟨U,hU⟩ := J.exists_germ ((theta_rep (sq_lt hq) (p/q)).smul a)
  have w : IsUnit U := by
    rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero,J.value hU]
    exact mul_ne_zero ha (mt (theta_zero (sq_lt hq) _ _).mp (Ne.symm (two_orbits hq p)))
  have t := J.mul_germ (hq:=hq) hU (theta_germ (sq_lt hq) p m)
  rw [← funext e] at t
  have eq : l*R-r*L = U*taylor m p (single (q^2) (-p⁻¹)).val := J.unique c.determinant t
  rw [eq]
  obtain ⟨Z,hZ⟩ := theta_parameter (sq_lt hq) p hm
  exact ⟨↑(w.unit⁻¹)*Z,by rw [mul_mul_mul_comm,w.mul_val_inv,one_mul,← hZ]⟩

end
end EPI.Elliptic.TateLine
