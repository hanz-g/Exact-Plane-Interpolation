import EPIEllipticTateLineFunctions

/-! Extract a theta factor at a zero, on functions rather than sequences. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}

variable [IsUltrametricDist K]

variable {F G : Kˣ → K}


def theta (q u z : Kˣ) : K := tateTheta q (u⁻¹*z)

omit [IsUltrametricDist K] in
theorem theta_value (hq : ‖(q : K)‖ < 1) (u z : Kˣ) :
    value hq (by decide) z (single q (-u⁻¹)) = theta q u z := by
  rw [value_single,neg_neg,theta]

omit [IsUltrametricDist K] in
theorem theta_rep (hq : ‖(q : K)‖ < 1) (u : Kˣ) :
    Represents hq (-u⁻¹) 1 (theta q u) :=
  ⟨by decide,single q (-u⁻¹),theta_value hq u⟩

theorem theta_zero (hq : ‖(q : K)‖ < 1) (u z : Kˣ) :
    theta q u z = 0 ↔ cl q z = cl q u := by
  rw [← theta_value hq,block_zero]

theorem Represents.factor (f : Represents hq (c * -u⁻¹) (d+1) F)
    (hd : 0 < d) (h : F u = 0) :
    ∃ G, Represents hq c d G ∧ ∀ z, F z = G z * theta q u z := by
  obtain ⟨p,f,k⟩ := f
  obtain ⟨g,rfl,_⟩ := (divide hq hd c u f).mp ((k u).trans h)
  exact ⟨fun z => value hq hd z g,⟨hd,g,fun _ => rfl⟩,fun z => by
    rw [← k,value_product hq hd (by decide),theta_value]⟩

end
end EPI.Elliptic.TateLine
