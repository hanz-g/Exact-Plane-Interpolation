import BiranIINativeCentralCycleGenericAffineFree
import BiranIINativeCentralCycleAffineFreeSheaf
import BiranIINativeCentralCycleGraphComparison
import BiranIINativeCentralCycleDenseEuler
import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Tensor
import TauCeti.AlgebraicGeometry.LineBundle.Degree

/-! The rank-to-degree formula for an actual coherent module on an
integral proper component of the original central curve. A genuine
common graph on the native generic affine open and finite-supported
kernel/cokernel compare with a globally free module. The rank is
chosen once before every tested actual line. -/
namespace BiranII.NativeCentralCycleCoherentRankDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeCentralCycleGenericAffineFree BiranII.NativeCentralCycleAffineFreeSheaf
open BiranII.NativeCentralCycleGraphComparison BiranII.NativeCentralCycleDenseEuler
open BiranII.NativeCentralCycleEulerStep
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

private theorem free_delta
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    (L : InvertibleSheaf X) (I : Type u) [Finite I] :
    centralTwistEulerDelta k L.obj (SheafOfModules.free (R := X.ringCatSheaf) I) =
      (Nat.card I : ℤ) * L.eulerDegree k := by
  let _ : Fintype I := Fintype.ofFinite I
  let _ : HasBiproduct (C := X.Modules) (fun _ : I => L.obj) :=
    HasBiproduct.of_hasCoproduct _
  let e : (⨁ fun _ : I => L.obj) ≅ L.obj ⊗
      SheafOfModules.free (R := X.ringCatSheaf) I :=
    L.obj.biproductConstIsoTensorFree (R := X.sheaf) I
  unfold centralTwistEulerDelta
  rw [← eulerCharBelow_congr k e 2,
    eulerCharBelow_biproduct_const k L.obj I 2,
    eulerCharBelow_free X k I 2,
    InvertibleSheaf.eulerDegree_eq_sub_unit,
    Nat.card_eq_fintype_card]
  ring

/-- A single actual nonnegative generic rank works simultaneously
for every line on the same proper integral component. The rank is
the finrank on an actual nonempty affine neighbourhood of the
generic point; it is not a supplied abstract coefficient. -/
theorem actual_native_central_cycle_coherent_rank_degree
    (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))]
    [IsProper (X ↘ Spec (CommRingCat.of k))] [IsIntegral X]
    (hDim : topologicalKrullDim X ≤ 1) (M : X.Modules) [M.IsFinitePresentation] :
    ∃ (r : ℕ) (U : X.Opens), IsAffineOpen U ∧ genericPoint X ∈ U ∧
      r = Module.finrank Γ(X,U) Γ(M,U) ∧
      ∀ L : InvertibleSheaf X,
        centralTwistEulerDelta k L.obj M = (r : ℤ) * L.eulerDegree k := by
  let _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (CommRingCat.of k))
  obtain ⟨U,hU,hη,hFree⟩ := actual_native_central_cycle_generic_affine_free M
  obtain ⟨I,hI,hr,⟨e⟩⟩ := actual_native_central_cycle_affine_free_sheaf M U hU hη hFree
  let _ : Finite I := hI
  let P : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) I
  let _ : P.IsFinitePresentation := inferInstance
  let e' : M.restrict U.ι ≅ P.restrict U.ι := e
  obtain ⟨G,hG,p,q,hp,hq⟩ :=
    actual_native_central_cycle_common_graph_comparison M P U e'
  let _ : G.IsFinitePresentation := hG
  refine ⟨Nat.card I,U,hU,hη,hr,fun L => ?_⟩
  have hp' := actual_native_central_cycle_dense_comparison_euler k hDim L p U hη hp
  have hq' := actual_native_central_cycle_dense_comparison_euler k hDim L q U hη hq
  exact hp'.symm.trans (hq'.trans (free_delta k L I))

end
end BiranII.NativeCentralCycleCoherentRankDegree
