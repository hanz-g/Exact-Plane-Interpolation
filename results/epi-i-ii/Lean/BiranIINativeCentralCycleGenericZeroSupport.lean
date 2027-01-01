import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

namespace BiranII.NativeCentralCycleDenseEuler
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

/-- Actual finite support of a coherent sheaf vanishing on the
chosen open containing the genuine generic point. -/
theorem actual_native_central_cycle_generic_zero_finite_support
    {X : Scheme.{u}} [IsNoetherian X] [IsIntegral X]
    (hDim : topologicalKrullDim X ≤ 1) (M : X.Modules) [M.IsFinitePresentation]
    (U : X.Opens) (hU : genericPoint X ∈ U) (hZero : IsZero (M.restrict U.ι)) :
    {x : X | Nontrivial (M.presheaf.stalk x)}.Finite := by
  let hM (V : X.affineOpens) : Module.Finite Γ(X,V) Γ(M,V) :=
    M.finite_sections_of_isAffineOpen V V.property
  refine TauCeti.AlgebraicGeometry.Scheme.finite_of_isClosed_of_genericPoint_notMem hDim
    (M.isClosed_setOf_nontrivial_stalk hM) ?_
  intro h
  have hs : genericPoint X ∈ (M.annihilator hM).support :=
    (M.mem_support_annihilator_iff_nontrivial_stalk hM).mpr h
  exact Set.disjoint_left.mp
    (M.disjoint_support_annihilator_of_isZero_restrict hM U hZero) hU hs

end
end BiranII.NativeCentralCycleDenseEuler
