import EPIEllipticTateLineDoublePeriod

/-! Away from finitely many orbits, equality on the cover determines the coefficients even if the multipliers were specified separately. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}

variable [IsUltrametricDist K]

variable {F G : Kˣ → K}

variable {p z : Kˣ}


theorem agree (hq : ‖(q : K)‖ < 1) (hd : 0 < d) (f : Space q b d) (g : Space q c d)
    (s : Finset (Point q)) (e : ∀ z, cl q z ∉ s → value hq hd z f = value hq hd z g) :
    f.val = g.val := by
  by_cases h : b = c
  · subst c
    rw [unique hq hd s e]
  have ez : ∀ z, cl q z ∉ s → value hq hd z f = 0 := by
    intro z hz
    have y := e (q*z) (by rw [cl_mul_q];exact hz)
    rw [recurrence,recurrence,← e z hz] at y
    by_contra hy
    exact h (inv_injective (mul_right_cancel (Units.ext (mul_right_cancel₀ hy y))))
  have sf : f = 0 := separates hq hd b s f ez
  have sg : g = 0 := separates hq hd c s g fun z hz => (e z hz).symm.trans (ez z hz)
  rw [sf,sg]
  rfl

theorem compare (hq : ‖(q : K)‖ < 1) (hd : 0 < d) (f : Space q b d) (g : Space q c d)
    (s : Finset (Point q)) (v : Kˣ) (r : K) (k : ℤ)
    (e : ∀ u, cl q u ∉ s →
      value hq hd (v*u) f = r * (↑(u^k) * value hq hd u g)) (j : ℤ) :
    ↑(v^j) * f.val j = r * g.val (j-k) := by
  have h := agree hq hd (dilate v f) (r • mono k g) s (fun u hu => by
    rw [value_dilate,map_smul,smul_eq_mul,value_mono,e u hu])
  exact congrFun h j

end
end EPI.Elliptic.TateLine
