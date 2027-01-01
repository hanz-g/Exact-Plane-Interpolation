import EPIEllipticTateLineOneMarkDivision

/-! Repeated division on paired sections. The same computation returns the regular quotients and their local identity with the full determinant power. -/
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

variable {ι : Type*} {H : ι → Kˣ → K} {T : ι → PowerSeries K}
    {b₀ : ι → Kˣ} {δ : PowerSeries K}


omit [CompleteSpace K] [IsUltrametricDist K] in
theorem drop_power {d : ℕ} {V : P₀} (e : δ ≠ 0) (u : δ ∣ X)
    (h : X^(d+1) ∣ δ * V) : X^d ∣ V := by
  rw [pow_succ'] at h
  have w := (mul_dvd_mul u (dvd_refl (X^d : P₀))).trans h
  obtain ⟨y,hy⟩ := w
  exact ⟨y,mul_left_cancel₀ e (hy.trans (mul_assoc _ _ _))⟩

variable (J : Disc (sq_lt hq) p)

theorem Disc.divide_power (t : J.sys.has (detWeight q p) 2 (det q p,δ))
    (e : δ ≠ 0) (u : δ ∣ X)
    (hp : cl q p ≠ 1) (h₂ : (2:K) ≠ 0) (hd : 0 < d) (m : ℕ)
    (f : ∀ i, J.sys.has (b₀ i) (d+2*m) (H i,T i))
    (h : Paired q H) (w : ∀ i, X^m ∣ T i) :
    ∃ (G : ι → Kˣ → K) (V : ι → PowerSeries K),
      (∀ i, J.sys.has (b₀ i / detWeight q p ^ m) d (G i,V i)) ∧
      (∀ i z, H i z = det q p z^m * G i z) ∧ ∀ i, T i = δ^m * V i := by
  induction m generalizing b₀ H T with
  | zero =>
    refine ⟨H,T,?_,by simp,by simp⟩
    simpa using f
  | succ m ih =>
    rw [show d+2*(m+1)=d+2*m+2 by omega] at f
    have z : ∀ i, X ∣ T i := fun i => (dvd_pow_self _ (by omega : m+1 ≠ 0)).trans (w i)
    obtain ⟨L,M,r,s,j,k⟩ := J.reduce (hq:=hq) t hp h₂ (by omega) f h z
    obtain ⟨G,V,a,b,c⟩ := ih r s (fun i => drop_power e u (by rw [← k];exact w i))
    refine ⟨G,V,?_,?_,?_⟩
    · intro i
      rw [pow_succ' (detWeight q p) m,← div_div]
      exact a i
    · intro i z
      rw [j,b,pow_succ',mul_assoc]
    · intro i
      rw [k,c,pow_succ',mul_assoc]

end
end EPI.Elliptic.TateLine
