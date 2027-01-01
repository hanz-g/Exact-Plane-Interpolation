import EPIEllipticTateLineMonomial

/-! Restriction from the original period to its square leaves the Laurent sequence unchanged. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}



variable {F G : Kˣ → K}

variable {p z : Kˣ}


def twice (f : Space q c d) : Space (q^2) (c^2*q^d) (2*d) :=
  ⟨f.val, by
    intro j
    have e : ∀ i : ℤ, f.val (i+d) = ↑(c*q^i) * f.val i := f.property
    rw [show j+↑(2*d) = j+↑d+↑d by omega,e (j+d),e j,zpow_add,zpow_natCast]
    rw [sq c, sq q,mul_zpow]
    simp only [Units.val_mul]
    ring⟩

theorem value_twice (hq : ‖(q : K)‖ < 1) (hd : 0 < d) (f : Space q c d) (u : Kˣ) :
    value (sq_lt hq) (by omega) u (twice f) = value hq hd u f := rfl

theorem Represents.twice (f : Represents hq c d F) :
    Represents (sq_lt hq) (c^2*q^d) (2*d) F := by
  obtain ⟨hd,f,hf⟩ := f
  exact ⟨by omega,TateLine.twice f,hf⟩

end
end EPI.Elliptic.TateLine
