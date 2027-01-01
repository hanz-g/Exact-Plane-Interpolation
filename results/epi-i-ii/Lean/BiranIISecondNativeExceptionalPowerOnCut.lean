import BiranIIOriginalFirstNativeExceptionalTwistPowerIso
import EPIActualPositiveProjTwistingAdjoint

/-! The native exceptional power module on a marked Rees Proj pulls back
to the corresponding native power on the original coefficient-cut Rees Proj.
The map is the official adjoint of the very same graded map. -/
namespace BiranII.SecondNativeExceptionalPowerOnCut
open AlgebraicGeometry CategoryTheory reesAlgebra
open BiranII.OriginalFirstNativeExceptionalIdealSheaf
open BiranII.OriginalFirstNativeExceptionalTwistPowerIso
set_option autoImplicit false
noncomputable section
universe u w

variable {A B : Type u} [CommRing A] [CommRing B]
variable (f : A →+* B) (J : Ideal A)
variable (p : (grade J) →+*ᵍ (grade (J.map f)))
variable (hp : HomogeneousIdeal.irrelevant (grade (J.map f)) ≤
  (HomogeneousIdeal.irrelevant (grade J)).map p)
variable {ι : Type w} (x : ι → A) (hx : ∀ i, x i ∈ J)
variable (hJ : Ideal.span (Set.range x) = J)

include x hx hJ in
theorem native_rees_parameter_cut_twisting_isIso (n : ℕ) :
    IsIso (Proj.actualPositiveTwistingArrow p hp n) :=
  Proj.actual_positive_twisting_arrow_isIso_of_degree_one_cover p hp n
    (fun i => monomialDegreeOne (hx i)) (fun i => monomialDegreeOne_mem_grade (hx i))
    (Proj.iSup_basicOpen_eq_top (grade J) (fun i => monomialDegreeOne (hx i))
      (irrelevant_eq_span_monomialDegreeOne hJ).le)

def native_rees_parameter_cut_exceptional_power_iso (n : ℕ) :
    (Scheme.Modules.pullback (Proj.map p hp)).obj (firstNativeExceptionalIdealSheaf J ^ n).sheaf ≅
      (firstNativeExceptionalIdealSheaf (J.map f) ^ n).sheaf := by
  let _ : IsIso (Proj.actualPositiveTwistingArrow p hp n) :=
    native_rees_parameter_cut_twisting_isIso f J p hp x hx hJ n
  let y : ι → B := fun i => f (x i)
  have hy (i : ι) : y i ∈ J.map f := Ideal.mem_map_of_mem f (hx i)
  have hJ₀ : Ideal.span (Set.range y) = J.map f := by
    change Ideal.span (Set.range (f ∘ x)) = J.map f
    rw [Set.range_comp, ← Ideal.map_span, hJ]
  exact (Scheme.Modules.pullback (Proj.map p hp)).mapIso
      (originalFirstNativeExceptionalTwistPowerIso J x hx hJ n).symm ≪≫
    asIso (Proj.actualPositiveTwistingArrow p hp n) ≪≫
    originalFirstNativeExceptionalTwistPowerIso (J.map f) y hy hJ₀ n

end
end BiranII.SecondNativeExceptionalPowerOnCut
