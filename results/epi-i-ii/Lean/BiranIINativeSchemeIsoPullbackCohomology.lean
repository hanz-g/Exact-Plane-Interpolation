import BiranIINativeClosedImmersionCohomology
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! Genuine all-degree ground-linear cohomology transport along a scheme isomorphism, including
a specified module isomorphism to the actual pullback. The pullback is an equivalence for the
actual inverse scheme arrow, so its actual push-pull adjunction unit is invertible. Existing
closed-immersion cohomology supplies the linear comparison; no Leray/coherent backend. -/
namespace BiranII.NativeSchemeIsoPullbackCohomology
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeClosedImmersionCohomology
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def nativeSchemeIsoPullbackEquivalence {X Y : Scheme.{u}} (e : X ≅ Y) :
    Y.Modules ≌ X.Modules :=
  CategoryTheory.Equivalence.mk (Scheme.Modules.pullback e.hom) (Scheme.Modules.pullback e.inv)
    ((Scheme.Modules.pullbackComp e.inv e.hom ≪≫ Scheme.Modules.pullbackCongr e.inv_hom_id ≪≫ Scheme.Modules.pullbackId Y).symm)
    (Scheme.Modules.pullbackComp e.hom e.inv ≪≫ Scheme.Modules.pullbackCongr e.hom_inv_id ≪≫ Scheme.Modules.pullbackId X)

def nativeSchemeIsoPullbackCohomologyEquiv
    (k : Type u) [CommRing k] {X Y : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of k))]
    (e : X ≅ Y) [e.hom.IsOver (Spec (CommRingCat.of k))]
    (M : Y.Modules) (N : X.Modules)
    (eL : N ≅ (Scheme.Modules.pullback e.hom).obj M) (d : ℕ) :
    Cohomology N d ≃ₗ[k] Cohomology M d := by
  let E := nativeSchemeIsoPullbackEquivalence e
  let _ : (Scheme.Modules.pullback e.hom).IsEquivalence := by
    have hE := E.isEquivalence_functor
    change (Scheme.Modules.pullback e.hom).IsEquivalence at hE
    exact hE
  let adj := pullbackPushforwardAdjunction e.hom
  let _ : IsIso adj.unit := inferInstance
  let eU : M ≅ (Scheme.Modules.pushforward e.hom).obj
      ((Scheme.Modules.pullback e.hom).obj M) := asIso (adj.unit.app M)
  let _ : IsClosedImmersion e.hom := inferInstance
  exact (cohomologyBaseLinearEquivOfIso k eL d).trans
    ((nativeCohomologyPushforwardBaseLinearEquiv e.hom k
      ((Scheme.Modules.pullback e.hom).obj M) d).symm.trans
      (cohomologyBaseLinearEquivOfIso k eU d).symm)

theorem actual_native_scheme_iso_pullback_HOne_finite_and_finrank
    (k : Type u) [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of k))]
    (e : X ≅ Y) [e.hom.IsOver (Spec (CommRingCat.of k))]
    (M : Y.Modules) (N : X.Modules)
    (eL : N ≅ (Scheme.Modules.pullback e.hom).obj M)
    (hM : FiniteDimensional k (Cohomology M 1)) :
    FiniteDimensional k (Cohomology N 1) ∧
      Module.finrank k (Cohomology N 1) = Module.finrank k (Cohomology M 1) := by
  let _ : Module.Finite k (Cohomology M 1) := hM
  let c := nativeSchemeIsoPullbackCohomologyEquiv k e M N eL 1
  exact ⟨Module.Finite.equiv c.symm,c.finrank_eq⟩

end
end BiranII.NativeSchemeIsoPullbackCohomology
