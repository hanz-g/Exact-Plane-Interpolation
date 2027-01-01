import EPIEllipticTateLineWronskian

/-! Translations on the multiplicative cover and their exact effect on scalar coefficients. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}



variable {F G : Kˣ → K}

variable {p z : Kˣ}


def dilate (z : Kˣ) (f : Space q c d) : Space q (c*z^d) d :=
  ⟨fun j => ↑(z^j) * f.val j, by
    intro j
    have hf : f.val (j+d) = ↑(c*q^j) * f.val j := f.property j
    dsimp only
    rw [hf,zpow_add,zpow_natCast]
    simp only [Units.val_mul]
    ring⟩

theorem value_dilate (hq : ‖(q : K)‖ < 1) (hd : 0 < d) (f : Space q c d) (z u : Kˣ) :
    value hq hd u (dilate z f) = value hq hd (z*u) f := by
  refine (series hq _ _ _).unique ((series hq hd f (z*u)).congr_fun ?_)
  intro j
  symm
  change f.val j * ↑((z*u)^j) = ↑(z^j) * f.val j * ↑(u^j)
  rw [mul_zpow,Units.val_mul]
  ring

theorem Represents.dilate (f : Represents hq c d F) (z : Kˣ) :
    Represents hq (c*z^d) d (fun u => F (z*u)) := by
  obtain ⟨hd,f,hf⟩ := f
  exact ⟨hd,TateLine.dilate z f,fun u => (value_dilate hq hd f z u).trans (hf _)⟩

end
end EPI.Elliptic.TateLine
