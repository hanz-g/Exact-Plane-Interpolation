import TauCeti.AlgebraicGeometry.CartierDivisor.WeilComparison
import TauCeti.AlgebraicGeometry.CartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.Scheme.Regular
import EPINativeMovingDivisor

/-! Actual Cartier and Weil sheaf comparison in arbitrary dimension on
normal integral Noetherian schemes. This extends the existing curve
proof using algebraic Hartogs on integrally closed stalks, rather than
the one-dimensional regularity hypothesis. The actual fixed part is
then removed by the canonical rational-function section inclusion. -/
open AlgebraicGeometry CategoryTheory Order TopologicalSpace
namespace TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
set_option autoImplicit false
noncomputable section
universe u
section Normal
variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsNormalScheme X]
local instance normalCodimOneDVR (y : CodimensionOnePoint X) :
    IsDiscreteValuationRing (X.presheaf.stalk (y : X)) :=
  IsNormalScheme.isDiscreteValuationRing_stalk _ y.property

/-- A section of the Cartier divisor sheaf of `D` over `U` satisfies the Weil condition. -/
private lemma normalSectionsSubsetToWeilDivisor (D : CartierDivisor X) (U : X.Opens) :
    D.sections U ≤ SchemeWeilDivisor.sections D.toWeilDivisor U := by
  intro s hs
  apply SchemeWeilDivisor.mem_sections.mpr
  intro y hy
  have : Nonempty U := ⟨⟨y, hy⟩⟩
  by_cases hq : rationalFunctionsEquiv U s = 0
  · exact Or.inl hq
  right
  obtain ⟨f, hf⟩ := D.exists_isLocalEquationAt (y : X)
  obtain ⟨V, hyV, hV⟩ := isLocalEquationAt_iff.mp hf
  have : Nonempty V := ⟨⟨y, hyV⟩⟩
  let W : X.Opens := U ⊓ V
  have : Nonempty W := ⟨⟨y, hy, hyV⟩⟩
  let t := (rationalFunctions X).presheaf.map
    (homOfLE inf_le_left : W ⟶ U).op s
  have ht : t ∈ D.sections W := sections_map (homOfLE inf_le_left) hs
  obtain ⟨a, ha⟩ := (mem_sections_iff_of_rationalUnitClass_eq
    (W := W) inf_le_right hV).mp ht
  have hqW : rationalFunctionsEquiv W t = rationalFunctionsEquiv U s :=
    rationalFunctionsEquiv_map (homOfLE inf_le_left) s
  rw [hqW] at ha
  have hreg : 0 ≤ X.ord ((f : X.functionField) * rationalFunctionsEquiv U s) y := by
    rw [← ha]
    exact ord_germToFunctionField_nonneg a ⟨hy, hyV⟩
  have hcoeff := coeff_toWeilDivisor_eq_ord D y hyV f hV
  rw [X.ord_mul (Units.ne_zero f) hq, ← hcoeff] at hreg
  omega

/-- On a normal Noetherian integral scheme, a section satisfying the Weil condition of `D` over `U` lies in the Cartier
divisor sheaf of `D`. -/
private lemma normalToWeilDivisorSectionsSubset (D : CartierDivisor X) (U : X.Opens) :
    SchemeWeilDivisor.sections D.toWeilDivisor U ≤ D.sections U := by
  intro s hs
  apply mem_sections_iff_exists.mpr
  intro x hx
  obtain ⟨f, hf⟩ := D.exists_isLocalEquationAt x
  obtain ⟨V, hxV, hV⟩ := isLocalEquationAt_iff.mp hf
  let W : X.Opens := U ⊓ V
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have : Nonempty W := ⟨⟨x, hx, hxV⟩⟩
  have hord : ∀ y : CodimensionOnePoint X, (y : X) ∈ W →
      0 ≤ X.ord ((f : X.functionField) * rationalFunctionsEquiv U s) y := by
    intro y hyW
    have hyU : (y : X) ∈ U := hyW.1
    have hyV : (y : X) ∈ V := hyW.2
    have : Nonempty V := ⟨⟨y, hyV⟩⟩
    by_cases hq : rationalFunctionsEquiv U s = 0
    · simp [hq]
    have hbound := (SchemeWeilDivisor.mem_sections.mp hs y hyU).resolve_left hq
    have hcoeff := coeff_toWeilDivisor_eq_ord D y hyV f hV
    rw [hcoeff] at hbound
    rw [X.ord_mul (Units.ne_zero f) hq]
    omega
  obtain ⟨a, ha⟩ := exists_germToFunctionField_eq_of_ord_nonneg_of_isIntegrallyClosed
    (U := W) (fun _ _ ↦ inferInstance) hord
  have hxW : x ∈ W := ⟨hx, hxV⟩
  refine ⟨f, hf, ⟨X.presheaf.germ W x hxW a, ?_⟩⟩
  rw [X.algebraMap_germ_eq_germToFunctionField hxW, ha]

/-- The Cartier and Weil conditions define the same rational-function sections on a normal integral Noetherian scheme. -/
theorem actual_sections_eq_toWeilDivisor_normal (D : CartierDivisor X) (U : X.Opens) :
    D.sections U = SchemeWeilDivisor.sections D.toWeilDivisor U :=
  le_antisymm (normalSectionsSubsetToWeilDivisor D U) (normalToWeilDivisorSectionsSubset D U)


end Normal

section Factorial
variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
attribute [local instance] IsNormalScheme.of_uniqueFactorizationMonoid_stalk
local instance factorialCodimOneDVR (y : CodimensionOnePoint X) :
    IsDiscreteValuationRing (X.presheaf.stalk (y : X)) :=
  IsNormalScheme.isDiscreteValuationRing_stalk _ y.property

open SchemeWeilDivisor

/-- The actual canonical map of Cartier divisor sheaves after removing
the fixed Weil divisor is bijective on global sections. The input bound
is precisely the actual maximal fixed component characterization. -/
theorem actual_native_cartier_remove_fixed_part_global_sections
    (D F : SchemeWeilDivisor X) (hF : 0 ≤ F)
    (hBound : ∀ g : Additive X.functionFieldˣ,
      0 ≤ D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g →
      F ≤ D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) :
    let C := equivCartierDivisorOfUniqueFactorizationMonoid D
    let M := equivCartierDivisorOfUniqueFactorizationMonoid (D-F)
    ∃ i : M.sheaf ⟶ C.sheaf, i ≫ C.sheafι = M.sheafι ∧
      Function.Bijective (Scheme.Modules.Hom.app i ⊤) := by
  let C := equivCartierDivisorOfUniqueFactorizationMonoid D
  let M := equivCartierDivisorOfUniqueFactorizationMonoid (D-F)
  have hC : C.toWeilDivisor = D :=
    toWeilDivisor_equivCartierDivisorOfUniqueFactorizationMonoid D
  have hM : M.toWeilDivisor = D-F :=
    toWeilDivisor_equivCartierDivisorOfUniqueFactorizationMonoid (D-F)
  have hLe (U : X.Opens) : M.sections U ≤ C.sections U := by
    rw [actual_sections_eq_toWeilDivisor_normal M U,
      actual_sections_eq_toWeilDivisor_normal C U,hC,hM]
    exact SchemeWeilDivisor.sections_mono (sub_le_self D hF) U
  have hEq : M.sections ⊤ = C.sections ⊤ := by
    rw [actual_sections_eq_toWeilDivisor_normal M ⊤,
      actual_sections_eq_toWeilDivisor_normal C ⊤,hC,hM]
    exact (EPI.NativeMovingDivisor.actual_native_remove_fixed_part_sections D F hF hBound).1
  let hφ : ∀ (U : X.Opens) (s : Γ(M.sheaf,U)), Scheme.Modules.Hom.app M.sheafι U s ∈
      C.sections U := fun U s => hLe U (M.sheafι_app_mem U s)
  let i := C.sheafLift M.sheafι hφ
  refine ⟨i,C.sheafLift_ι _ _,?_,?_⟩
  · intro a b h
    apply M.sheafι_app_injective ⊤
    have he := congrArg (fun z : Γ(C.sheaf,⊤) => Scheme.Modules.Hom.app C.sheafι ⊤ z) h
    exact (C.sheafι_app_sheafLift M.sheafι hφ ⊤ a).symm.trans
      (he.trans (C.sheafι_app_sheafLift M.sheafι hφ ⊤ b))
  · intro b
    let s := Scheme.Modules.Hom.app C.sheafι ⊤ b
    have hs : s ∈ M.sections ⊤ := hEq.symm ▸ C.sheafι_app_mem ⊤ b
    let a : Γ(M.sheaf,⊤) := sectionMk s hs
    refine ⟨a,C.sheafι_app_injective ⊤ ?_⟩
    exact (C.sheafι_app_sheafLift M.sheafι hφ ⊤ a).trans (sheafι_app_sectionMk s hs)

end Factorial
end
end TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
