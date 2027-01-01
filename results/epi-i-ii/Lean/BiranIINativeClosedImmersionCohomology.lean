import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic
import BiranIINativeHOneGlobalCokernel
import TauCeti.AlgebraicGeometry.Modules.GlobalSections

/-! All-degree actual closed-immersion cohomology comparison over the same ground ring. This is
the exact additive and scalar portion of pinned TauCeti.Cohomology.ClosedImmersion.Basic/Linear
(Apache-2.0), using the exact official additive Basic comparison and its naturality. No
coherence or projectivity assumption is needed. -/
namespace BiranII.NativeClosedImmersionCohomology
open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f]

def nativeCohomologyPushforwardNatIso (n : ℕ) :
    pushforward f ⋙ cohomologyFunctor Y n ≅ cohomologyFunctor X n :=
  TauCeti.AlgebraicGeometry.cohomologyPushforwardNatIso f n

def nativeCohomologyPushforwardIso (M : X.Modules) (n : ℕ) :
    AddCommGrpCat.of (Cohomology ((pushforward f).obj M) n) ≅
      AddCommGrpCat.of (Cohomology M n) :=
  (nativeCohomologyPushforwardNatIso f n).app M

theorem actual_native_cohomologyPushforwardIso_naturality {M N : X.Modules} (α : M ⟶ N) (n : ℕ) :
    (pushforward f ⋙ cohomologyFunctor Y n).map α ≫
        (nativeCohomologyPushforwardIso f N n).hom =
      (nativeCohomologyPushforwardIso f M n).hom ≫ (cohomologyFunctor X n).map α :=
  (nativeCohomologyPushforwardNatIso f n).hom.naturality α

theorem actual_native_cohomologyPushforwardIso_hom_smul (M : X.Modules) (n : ℕ) (r : Γ(Y, ⊤))
    (x : Cohomology ((pushforward f).obj M) n) :
    (nativeCohomologyPushforwardIso f M n).hom (r • x) =
      f.appTop r • (nativeCohomologyPushforwardIso f M n).hom x := by
  rw [cohomology_smul,cohomology_smul]
  have h := ConcreteCategory.congr_hom
    (actual_native_cohomologyPushforwardIso_naturality f (M.globalSectionsSmul (f.appTop r)) n) x
  simp only [Functor.comp_map,pushforward_map_globalSectionsSmul] at h
  erw [AddCommGrpCat.comp_apply,AddCommGrpCat.comp_apply] at h
  exact h

def nativeCohomologyPushforwardBaseLinearEquiv (k : Type u) [CommRing k]
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [f.IsOver (Spec (.of k))]
    (M : X.Modules) (n : ℕ) :
    Cohomology ((pushforward f).obj M) n ≃ₗ[k] Cohomology M n where
  __ := (nativeCohomologyPushforwardIso f M n).addCommGroupIsoToAddEquiv
  map_smul' r x := by
    have hr : f.appTop (baseRingToGlobalSections k Y r) = baseRingToGlobalSections k X r := by
      rw [baseRingToGlobalSections_apply,baseRingToGlobalSections_apply,
        ← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,HomIsOver.comp_over]
    change (nativeCohomologyPushforwardIso f M n).hom (r • x) =
      r • (nativeCohomologyPushforwardIso f M n).hom x
    simp only [base_smul_cohomology]
    rw [actual_native_cohomologyPushforwardIso_hom_smul,hr]

end
end BiranII.NativeClosedImmersionCohomology
