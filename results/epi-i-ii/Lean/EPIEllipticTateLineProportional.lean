import EPIEllipticTateLineFactor

/-! One-dimensional spaces and the two simple factors of a section of degree two. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}

variable [IsUltrametricDist K]

variable {F G : Kˣ → K}


theorem Represents.one (f : Represents hq (-u⁻¹) 1 F) :
    ∃ r : K, ∀ z, F z = r * theta q u z := by
  classical
  let _ := infinite_point hq
  obtain ⟨v,h⟩ := avoid (q:=q) {cl q u}
  have w : theta q u v ≠ 0 :=
    mt (theta_zero hq u v).mp (by simpa using h)
  obtain ⟨hd,f,k⟩ := f
  have j : Function.Injective (value (c:=-u⁻¹) (d:=1) hq hd v) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((finrank_tateThetaCoefficients q (-u⁻¹) 1 hd).trans (finrank_self K).symm)).mpr
    intro x
    exact ⟨(x / theta q u v) • single q (-u⁻¹),
      by rw [map_smul,smul_eq_mul,theta_value,div_mul_cancel₀ _ w]⟩
  let r := F v / theta q u v
  have e : f = r • single q (-u⁻¹) := by
    apply j
    dsimp [r]
    rw [k,map_smul,smul_eq_mul,theta_value,div_mul_cancel₀ _ w]
  exact ⟨r,fun z => by rw [← k,e,map_smul,smul_eq_mul,theta_value]⟩

theorem Represents.two {v : Kˣ} (f : Represents hq (-v⁻¹ * -u⁻¹) 2 F) (h : F u = 0) :
    ∃ r : K, ∀ z, F z = r * theta q v z * theta q u z := by
  obtain ⟨G,g,k⟩ := f.factor (d:=1) (by decide) h
  obtain ⟨r,w⟩ := g.one
  exact ⟨r,fun z => by rw [k,w]⟩

end
end EPI.Elliptic.TateLine
