import EPIEllipticMarkedCubicSmoothBridgeZero

/-! Transport of a degree-zero quotient of two lines of multidegree (1,0). A common change of frame cancels, including for differently normalized sections. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open EPI.CobleOppositeRuling
open scoped Matrix
variable {K : Type*} [Field K]
variable {a b f g : Bool → K}

def CompatibleEnds (a b f g : Bool → K) : Prop :=
  ∃ c : Kˣ, ∀ i, a i * f i = c.val * b i * g i

theorem CompatibleEnds.quotient (h : CompatibleEnds a b f g)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hf : ∀ i, f i ≠ 0) (hg : ∀ i, g i ≠ 0) :
    rootPoint b / rootPoint a = (f false / f true) / (g false / g true) := by
  obtain ⟨c,e⟩ := h
  unfold rootPoint
  rw [neg_div_neg_eq]
  have := ha false
  have := hb true
  have := ha true
  have := hf true
  have := hg false
  have := hg true
  field_simp
  linear_combination b false * g false * e true - b true * g true * e false

theorem CompatibleEnds.of_sections
    {x : LinearMap.ker (jump a)} {y : LinearMap.ker (jump b)}
    (u : x ≠ 0) (v : y ≠ 0)
    (h : CompatibleEnds (endpoint x.val.1) (endpoint y.val.1) f g) :
    CompatibleEnds a b f g := by
  obtain ⟨c,e⟩ := h
  let l := Units.mk0 x.val.2 (bridge_coefficient_ne a u)
  let r := Units.mk0 y.val.2 (bridge_coefficient_ne b v)
  refine ⟨c*r/l,fun i => ?_⟩
  have z := e i
  rw [(mem_jump a).mp x.property,(mem_jump b).mp y.property] at z
  rw [Units.val_div_eq_div_val,Units.val_mul]
  change _ = (c.val*y.val.2 / x.val.2) * _ * _
  have := bridge_coefficient_ne a u
  field_simp
  linear_combination z

end
end EPI.Elliptic.MarkedCubic
