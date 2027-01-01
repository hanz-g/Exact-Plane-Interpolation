import EPIEllipticTateLineDilation

/-! Multiplication by an arbitrary integral power shifts the Laurent sequence literally. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}



variable {F G : Kˣ → K}

variable {p z : Kˣ}


def mono (k : ℤ) (f : Space q c d) : Space q (c*q^(-k)) d :=
  ⟨fun j => f.val (j-k), by
    intro j
    have hf : f.val (j-k+d) = ↑(c*q^(j-k)) * f.val (j-k) := f.property (j-k)
    dsimp only
    rw [show j+d-k = j-k+d by omega,hf,mul_assoc,← zpow_add,show -k+j=j-k by omega]⟩

theorem value_mono (hq : ‖(q : K)‖ < 1) (hd : 0 < d) (f : Space q c d) (k : ℤ) (u : Kˣ) :
    value hq hd u (mono k f) = ↑(u^k) * value hq hd u f := by
  have e := (Equiv.subRight k).hasSum_iff.mpr (series hq hd f u)
  refine (series hq _ _ _).unique ((e.mul_left (↑(u^k) : K)).congr_fun ?_)
  intro j
  symm
  change ↑(u^k) * (f.val (j-k) * ↑(u^(j-k))) = f.val (j-k) * ↑(u^j)
  rw [show u^j = u^k * u^(j-k) by rw [← zpow_add]; congr 1; omega,Units.val_mul]
  ring

theorem Represents.mono (f : Represents hq c d F) (k : ℤ) :
    Represents hq (c*q^(-k)) d (fun u => ↑(u^k) * F u) := by
  obtain ⟨hd,f,hf⟩ := f
  exact ⟨hd,TateLine.mono k f,fun u => (value_mono hq hd f k u).trans (by rw [hf])⟩

end
end EPI.Elliptic.TateLine
