import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Group.Units.Basic

/-! The prescribed included unit determines its inverse frame scalar,
without rewriting any native module or scheme equality. -/
namespace EPI.ActualMappedInverseUnitFrameValue
set_option autoImplicit false
universe u v w
variable {S : Type u} {R : Type v} {M : Type w} [CommRing S] [CommRing R] [AddCommMonoid M] [Module R M]

theorem mapped_inverse_unit_frame_value_of_same_included_value
    (p : S→+*R) (a : S) (b : Sˣ) (hb : (↑b : S)=a) (x y : M)
    (h : ∃ b₀ : Sˣ, (↑b₀ : S)=a ∧ x=p (↑b₀⁻¹ : S) • y) :
    x=p (↑b⁻¹ : S) • y := by
  obtain ⟨b₀,h₀,hx⟩ := h
  have e : b₀=b := by
    apply Units.ext
    exact h₀.trans hb.symm
  exact hx.trans (congrArg (fun z : Sˣ => p (↑z⁻¹ : S) • y) e)

end EPI.ActualMappedInverseUnitFrameValue
