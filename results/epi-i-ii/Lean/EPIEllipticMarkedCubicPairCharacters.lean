import EPIEllipticMarkedCubicReflectedCharacters
import EPIEllipticMarkedCubicIntegralOldBasis

/-! The old character of a difference of two marked ideals is a quotient of the monic branch values -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open EPI.Incidence EPI.Incidence.Marked EPI.Incidence.Coble
open EPI.Incidence.Coble.FirstNormalNativeConductor EPI.Incidence.Coble.FirstNormalNativeLine
open FastCurve Finset
variable {K : Type*} [Field K] (e : Fld →+* K)

theorem mark_degree (j : Ten) : Kdot (oldIdealAt j) = 1 := by
  simp [Kdot,pair,canonical,oldIdealAt]

theorem mark_diff (i j : Ten) : Kdot (oldIdealAt i - oldIdealAt j) = 0 := by
  have h : Kdot (oldIdealAt i - oldIdealAt j) =
      Kdot (oldIdealAt i) - Kdot (oldIdealAt j) := by simp [Kdot,sub_eq_add_neg]
  rw [h,mark_degree,mark_degree,sub_self]

theorem on_atom (i : Fin 9) (b : Bool) :
    planeCharacter e (oldIdealAt (indexOf i)) b =
      (actualOriginalNativeFinitePairEndpointValue K e b i)⁻¹ := by
  have hi : Function.Injective indexOf := by
    intro k l t
    have h := congrArg ordered t
    rw [ordered_index,ordered_index] at h
    exact Option.some.inj h
  simp only [planeCharacter,oldFrame,oldIdealAt,zpow_zero,one_div]
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro j _ v
    simp [show indexOf j ≠ indexOf i from fun z => v (hi z)]

theorem on_atom_difference (i j : Fin 9) :
    planeCharacter e (oldIdealAt (indexOf i) - oldIdealAt (indexOf j)) =
      ((fun b => actualOriginalNativeFinitePairEndpointValue K e b j) /
        fun b => actualOriginalNativeFinitePairEndpointValue K e b i) := by
  rw [planeCharacter_sub]
  funext b
  rw [Pi.div_apply,on_atom,on_atom,inv_div_inv]
  rfl

end
end EPI.Elliptic.MarkedCubic
