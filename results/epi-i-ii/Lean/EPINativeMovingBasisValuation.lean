import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Principal
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Sheaf
import Mathlib.LinearAlgebra.Span.Basic
import EPINativeMovingDivisor

/-! A spanning family of the actual rational sections of a moving
Weil divisor contains a section attaining the minimum order at every
codimension-one point. Otherwise every section would belong to the
actual divisor with that point subtracted, contradicting the effective
representative with zero coefficient. This is the exact native
minimum-valuation criterion needed for a primitive polynomial basis. -/
namespace EPI.NativeMovingBasisValuation
open AlgebraicGeometry TauCeti.AlgebraicGeometry SchemeWeilDivisor TopologicalSpace
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
  [Nonempty (⊤ : X.Opens)]
variable {ι : Type v}

/-- On the actual moving line, any spanning rational family has a
nonzero member attaining the smallest allowed valuation. -/
theorem actual_moving_spanning_family_minimum_order
    (D : SchemeWeilDivisor X) (y : CodimensionOnePoint X)
    (hMove : ∃ g : Additive X.functionFieldˣ,
      0 ≤ D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g ∧
      (D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) y = 0)
    (s : ι → Γ(Scheme.rationalFunctions X,⊤))
    (hSpan : Submodule.span Γ(X,⊤) (Set.range s) = sections D ⊤) :
    ∃ i, Scheme.rationalFunctionsEquiv (⊤ : X.Opens) (s i) ≠ 0 ∧
      X.ord (Scheme.rationalFunctionsEquiv (⊤ : X.Opens) (s i)) y = -WeilDivisor.coeff D y := by
  classical
  by_contra h
  have hMem (i : ι) : s i ∈ sections D ⊤ :=
    hSpan ▸ Submodule.subset_span (Set.mem_range_self i)
  have hLe : sections D ⊤ ≤ sections (D-WeilDivisor.ofPoint y) ⊤ := by
    rw [← hSpan]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply mem_sections_iff.mpr
    by_cases h0 : Scheme.rationalFunctionsEquiv (⊤ : X.Opens) (s i) = 0
    · exact Or.inl h0
    have hOrd := (mem_sections_iff.mp (hMem i)).resolve_left h0
    right
    intro z hz
    by_cases hzy : z = y
    · subst z
      rw [WeilDivisor.coeff_sub,WeilDivisor.coeff_ofPoint_self]
      have hb := hOrd y hz
      have hneq : X.ord (Scheme.rationalFunctionsEquiv (⊤ : X.Opens) (s i)) y ≠
          -WeilDivisor.coeff D y := fun he => h ⟨i,h0,he⟩
      omega
    · rw [WeilDivisor.coeff_sub,WeilDivisor.coeff_ofPoint_of_ne hzy,sub_zero]
      exact hOrd z hz
  obtain ⟨g,hEff,hZero⟩ := hMove
  let t := (Scheme.rationalFunctionsEquiv (⊤ : X.Opens)).symm
    ((g.toMul : X.functionFieldˣ) : X.functionField)
  have ht : Scheme.rationalFunctionsEquiv (⊤ : X.Opens) t =
      ((g.toMul : X.functionFieldˣ) : X.functionField) :=
    (Scheme.rationalFunctionsEquiv (⊤ : X.Opens)).apply_symm_apply _
  have htMem : t ∈ sections D ⊤ := by
    apply mem_sections_iff.mpr
    right
    intro z _
    rw [ht]
    exact (add_principalDivisor_nonneg_iff D g).mp hEff z
  have hLower := (mem_sections_iff.mp (hLe htMem)).resolve_left
    (fun h0 => (g.toMul).ne_zero (ht.symm.trans h0)) y trivial
  rw [ht,WeilDivisor.coeff_sub,WeilDivisor.coeff_ofPoint_self] at hLower
  change WeilDivisor.coeff (D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) y = 0 at hZero
  rw [WeilDivisor.coeff_add,coeff_principalDivisor] at hZero
  omega

/-- A common rational scaling with all nonnegative scaled orders and
at least one order zero identifies the exact original Weil coefficient.
Thus primitive coordinates determine the shifted divisor's coefficient
at the same prime, not merely at an independent model. -/
theorem actual_primitive_moving_basis_weil_coefficient
    (D : SchemeWeilDivisor X) (y : CodimensionOnePoint X)
    (hMove : ∃ g : Additive X.functionFieldˣ,
      0 ≤ D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g ∧
      (D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) y = 0)
    (s : ι → Γ(Scheme.rationalFunctions X,⊤))
    (hSpan : Submodule.span Γ(X,⊤) (Set.range s) = sections D ⊤)
    (scale : X.functionFieldˣ)
    (hPos : ∀ i, 0 ≤ X.ord ((scale : X.functionField) *
      Scheme.rationalFunctionsEquiv (⊤ : X.Opens) (s i)) y)
    (hZero : ∃ i, Scheme.rationalFunctionsEquiv (⊤ : X.Opens) (s i) ≠ 0 ∧
      X.ord ((scale : X.functionField) * Scheme.rationalFunctionsEquiv (⊤ : X.Opens) (s i)) y = 0) :
    WeilDivisor.coeff D y = X.ord (scale : X.functionField) y := by
  obtain ⟨i,hi,he⟩ := actual_moving_spanning_family_minimum_order D y hMove s hSpan
  have hPos' := hPos i
  rw [X.ord_mul scale.ne_zero hi,he] at hPos'
  obtain ⟨j,hj,hz⟩ := hZero
  have hjMem : s j ∈ sections D ⊤ := hSpan ▸ Submodule.subset_span (Set.mem_range_self j)
  have hOrd := (mem_sections_iff.mp hjMem).resolve_left hj y trivial
  rw [X.ord_mul scale.ne_zero hj] at hz
  omega

end
end EPI.NativeMovingBasisValuation
