import EPINativeMovingCartierPrimeAvoidance
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import Mathlib.LinearAlgebra.Basis.Basic

/-! A fixed-free actual Cartier moving line has a basis member
whose restriction to each specified original closed prime
component is nonzero. The component is the supplied original
closed subscheme (for example an exceptional divisor or infinity);
the point is its actual codimension-one point, not an auxiliary
generic point of another surface. -/
namespace EPI.NativeMovingBasisBoundaryRestriction
open AlgebraicGeometry CategoryTheory Order TopologicalSpace
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open EPI.NativeMovingCartierPrimeAvoidance
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k] {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  [X.Over (Spec (CommRingCat.of k))]
attribute [local instance] IsNormalScheme.of_uniqueFactorizationMonoid_stalk

theorem actual_native_moving_basis_boundary_restriction
    (D : SchemeWeilDivisor X)
    (hMove : ∀ y : CodimensionOnePoint X, ∃ g : Additive X.functionFieldˣ,
      0 ≤ D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g ∧
      (D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) y = 0)
    (I : X.IdealSheafData) (y : CodimensionOnePoint X) (hy : (y : X) ∈ I.support)
    {n : ℕ}
    (b : Module.Basis (Fin (n+1)) k Γ((actualMovingLine D).obj,⊤)) :
    let T := (actualMovingLine D).obj
    let j := I.subschemeι
    j.pullbackSectionsLE T ⊤ ⊤ j.preimage_top.ge (b 0) ≠ 0 ∨
      ∃ i : Fin n, j.pullbackSectionsLE T ⊤ ⊤ j.preimage_top.ge (b i.succ) ≠ 0 := by
  classical
  intro T j
  have hyRange : (y : X) ∈ Set.range I.subschemeι := by
    rw [I.range_subschemeι]
    exact hy
  obtain ⟨z,hz⟩ := hyRange
  obtain ⟨s,hs⟩ := actual_native_moving_line_no_fixed_codim_one D hMove y
  let _ : SheafOfModules.isInvertible X T := (actualMovingLine D).property
  let Q : I.subscheme.Modules := (Scheme.Modules.pullback j).obj T
  let ev := j.pullbackSectionsLE T ⊤ ⊤ j.preimage_top.ge
  have hsNZ : ev s ≠ 0 := by
    intro he
    have hNat : Q.nonvanishingLocus (ev s) = j ⁻¹ᵁ T.nonvanishingLocus s :=
      j.nonvanishingLocus_pullbackSectionsLE_top (M := T) s
    have hz' : z ∈ Q.nonvanishingLocus (ev s) := by
      rw [hNat]
      change j z ∈ T.nonvanishingLocus s
      exact hz.symm ▸ hs
    rw [he,nonvanishingLocus_zero] at hz'
    exact hz'
  by_contra h
  have hAll : ∀ i : Fin (n+1), ev (b i) = 0 := by
    intro i
    refine Fin.cases (motive := fun i => ev (b i) = 0) ?_ (fun a => ?_) i
    · by_contra hn
      exact h (Or.inl hn)
    · by_contra hn
      exact h (Or.inr ⟨a,hn⟩)
  apply hsNZ
  calc
    _ = ev (∑ i, b.repr s i • b i) := congrArg ev (b.sum_repr s).symm
    _ = ∑ i, ev (b.repr s i • b i) := map_sum ev _ _
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [base_smul_globalSections k X T,ev.map_smulₛₗ,hAll i,smul_zero]

end
end EPI.NativeMovingBasisBoundaryRestriction
