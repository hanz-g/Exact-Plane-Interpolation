import BiranIINativeClosedIdealActualCohomology
import BiranIINativeCohomologyFiniteProduct
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic

/-! The actual Euler characteristic of a finite product of closed push-pull restrictions on a
proper scheme. The real original closed subschemes and their actual induced ground maps are
retained. Finite cohomology is discharged by the official proper coherent cohomology theorem; no
seam restriction to dimension zero. -/
namespace BiranII.NativeProperClosedFamilyEuler
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeClosedLineDiagram BiranII.NativeFiniteUnionComponentCohomology
open BiranII.NativeCohomologyFiniteProduct
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w
attribute [local instance] nativeClosedIdealActualGround

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
variable [IsProper (X ↘ Spec (CommRingCat.of k))]

theorem actual_native_proper_closed_restriction_cohomology_finite
    (A : X.IdealSheafData) (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    Module.Finite k (Cohomology ((Scheme.Modules.pullback A.subschemeι).obj M) q) := by
  let _ : IsProper (A.subscheme ↘ Spec (CommRingCat.of k)) :=
    inferInstanceAs (IsProper (A.subschemeι ≫ X ↘ Spec (CommRingCat.of k)))
  let _ : ((Scheme.Modules.pullback A.subschemeι).obj M).IsFinitePresentation := inferInstance
  exact AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProper k _ q

theorem actual_native_proper_closed_family_product_cohomology
    {ι : Type w} [Fintype ι] (A : ι → X.IdealSheafData)
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    let F : ι → X.Modules := fun i => nativePushPullLine (A i).subschemeι M
    Module.Finite k (Cohomology (∏ᶜ F) q) ∧
      Module.finrank k (Cohomology (∏ᶜ F) q) =
        ∑ i, Module.finrank k (Cohomology ((Scheme.Modules.pullback (A i).subschemeι).obj M) q) := by
  intro F
  have hfin (i : ι) : Module.Finite k (Cohomology (F i) q) := by
    let _ : Module.Finite k (Cohomology ((Scheme.Modules.pullback (A i).subschemeι).obj M) q) :=
      actual_native_proper_closed_restriction_cohomology_finite k (A i) M q
    exact Module.Finite.equiv (nativeClosedIdealActualCohomologyEquiv k (A i) M q).symm
  have hRank (i : ι) : Module.finrank k (Cohomology (F i) q) =
      Module.finrank k (Cohomology ((Scheme.Modules.pullback (A i).subschemeι).obj M) q) :=
    (nativeClosedIdealActualCohomologyEquiv k (A i) M q).finrank_eq
  let _ : ∀ i, Module.Finite k (Cohomology (F i) q) := hfin
  let E := nativeCohomologyFiniteProductLinearEquiv k F q
  refine ⟨Module.Finite.equiv E.symm,E.finrank_eq.trans ?_⟩
  exact (Module.finrank_pi_fintype k).trans (Finset.sum_congr rfl fun i _ => hRank i)

/-- Exact alternating-sum readback from the original native product
of closed restrictions to the actual component schemes, at every
cutoff. All degrees on all these actual proper schemes are finite. -/
theorem actual_native_proper_closed_family_product_euler
    {ι : Type w} [Fintype ι] (A : ι → X.IdealSheafData)
    (M : X.Modules) [M.IsFinitePresentation] (N : ℕ) :
    let F : ι → X.Modules := fun i => nativePushPullLine (A i).subschemeι M
    eulerCharBelow k X (∏ᶜ F) N =
      ∑ i, eulerCharBelow k (A i).subscheme ((Scheme.Modules.pullback (A i).subschemeι).obj M) N := by
  intro F
  have hRank (q : ℕ) : Module.finrank k (Cohomology (∏ᶜ F) q) =
      ∑ i, Module.finrank k (Cohomology ((Scheme.Modules.pullback (A i).subschemeι).obj M) q) :=
    (actual_native_proper_closed_family_product_cohomology k A M q).2
  simp only [eulerCharBelow_def,hRank,Nat.cast_sum,Finset.mul_sum]
  exact Finset.sum_comm

end
end BiranII.NativeProperClosedFamilyEuler
