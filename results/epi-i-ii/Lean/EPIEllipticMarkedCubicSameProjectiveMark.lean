import EPIEllipticMarkedCubicFrameTransport

/-! For two nondegenerate endpoint rows, equality of old coordinates is exactly a constant rescaling. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open EPI.CobleOppositeRuling
open scoped Matrix
variable {K : Type*} [Field K]
variable {a b f g : Bool → K}




theorem rescale_of_root (ha : a true ≠ 0) (hb : b true ≠ 0)
    (eq : rootPoint a = rootPoint b) : ∃ c : Kˣ, ∀ i, a i = c.val * b i := by
  unfold rootPoint at eq
  rw [← neg_div,← neg_div] at eq
  have k : -a false * b true = -b false * a true := (div_eq_div_iff ha hb).mp eq
  refine ⟨Units.mk0 (a true / b true) (div_ne_zero ha hb),fun i => ?_⟩
  change a i = (a true / b true) * b i
  cases i
  · field_simp
    linear_combination -k
  · exact (div_mul_cancel₀ _ hb).symm

theorem CompatibleEnds.congr_rows {a' b' : Bool → K} (m : CompatibleEnds a b f g)
    (p : ∃ c : Kˣ, ∀ i, a' i = c.val * a i)
    (q : ∃ c : Kˣ, ∀ i, b' i = c.val * b i) :
    CompatibleEnds a' b' f g := by
  obtain ⟨u,r⟩ := p
  obtain ⟨v,s⟩ := q
  obtain ⟨c,t⟩ := m
  refine ⟨u*c/v,fun i => ?_⟩
  rw [r,s,mul_assoc,t,Units.val_div_eq_div_val,Units.val_mul]
  have hv := v.ne_zero
  field_simp

end
end EPI.Elliptic.MarkedCubic
