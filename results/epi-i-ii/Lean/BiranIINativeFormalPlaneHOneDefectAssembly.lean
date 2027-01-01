import BiranIIOriginalSecondFormalGenericWeightedHOneComparison
import BiranIIOriginalSecondFormalGenericPlaneFatLength
import BiranIINativeClosedWeightedLineHOneDefect
import BiranIINativeMarkedThickLineFlasque
import BiranIINativeWeightedTupleLineFlasque

/-! Rigid native proof of the same formal generic closed-evaluation defect.
The already verified ground-linear H¹ comparison and exact physical
fat target are consumed as their precise native predicates. All actual
rank-nullity/LES/CRT elaboration is at small typed variables, not the
large original second-family dependent telescope. -/
namespace BiranII.OriginalSecondFormalGenericPlaneHOneDefect
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.OriginalSecondFormalGenericWeightedHOneComparison
open BiranII.OriginalSecondFormalGenericPlaneFatLength
open BiranII.NativeClosedWeightedLineHOneDefect BiranII.NativeClosedLineDiagram
open BiranII.NativeMarkedThickLineFlasque BiranII.NativeWeightedTupleLineFlasque
open BiranII.NativePushforwardGlobalSectionsCokernel
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w'

def FormalGenericPlaneHOneDefect
    (Kη : Type u) [Field Kη] {F T : Scheme.{u}} {ν : Type w'}
    (rF : F ⟶ Spec (CommRingCat.of Kη)) (rT : T ⟶ Spec (CommRingCat.of Kη))
    (M : F.Modules) (Qη : T.Modules) (K : T.IdealSheafData)
    (s : Finset ν) (weight : ν → ℕ) : Prop :=
  let _ : F.Over (Spec (CommRingCat.of Kη)) := ⟨rF⟩
  let _ : T.Over (Spec (CommRingCat.of Kη)) := ⟨rT⟩
  Module.Finite Kη (Cohomology M 1) ∧
    Module.finrank Kη (Cohomology M 1) +
      Module.finrank Kη (LinearMap.range (nativeActualGroundSectionsMap Kη
        (nativePushPullLineUnit K.subschemeι Qη))) =
      ∑ a ∈ s, BiranII.tri (weight a)

/-- This is the actual rank identity for the literal single native
closed evaluation of K on Qη. The true marked base target, ground and
the existing native comparison are kept. -/
theorem actual_native_formal_plane_HOne_defect_from_comparison
    (Kη : Type u) [Field Kη] {E X F T : Scheme.{u}} {ν : Type w'}
    (g : Spec (CommRingCat.of Kη) ⟶ E) (f : T ⟶ X)
    (rF : F ⟶ Spec (CommRingCat.of Kη)) (rT : T ⟶ Spec (CommRingCat.of Kη))
    (qE : ν → (E ⟶ X)) (M : F.Modules) (Qη : T.Modules) (K : T.IdealSheafData)
    (s : Finset ν) (weight : ν → ℕ)
    (hQη : HasNativeCofinalFrames Qη) (hZeroQ : Subsingleton (Cohomology Qη 1))
    (hComp : FormalGenericWeightedHOneComparison Kη rF rT M (siteTensor Qη K.sheaf))
    (hFat : FormalGenericSelectedFatTarget Kη g f rT qE s weight K Qη) :
    FormalGenericPlaneHOneDefect Kη rF rT M Qη K s weight := by
  classical
  let _ : T.Over (Spec (CommRingCat.of Kη)) := ⟨rT⟩
  let _ : F.Over (Spec (CommRingCat.of Kη)) := ⟨rF⟩
  let _ : Subsingleton (Cohomology Qη 1) := hZeroQ
  have hOld : FiniteDimensional Kη (Cohomology Qη 1) := Module.Finite.of_finite
  have hZero : Module.finrank Kη (Cohomology Qη 1) = 0 := Module.finrank_zero_of_subsingleton
  change Nonempty (Cohomology M 1 ≃ₗ[Kη] Cohomology (siteTensor Qη K.sheaf) 1) at hComp
  obtain ⟨e⟩ := hComp
  obtain ⟨mSel,hm,hDisj,hK,hJet,hLen⟩ := hFat
  let _ : ∀ a, IsClosedImmersion (mSel a) := fun a => (hm a).2.2.1
  have hFla : (nativePushPullLine K.subschemeι Qη).presheaf.IsFlasque :=
    actual_native_weighted_tuple_line_isFlasque s (fun a => (mSel a).ker) weight K hK hDisj Qη hQη
      (fun a => actual_native_marked_thick_line_isFlasque (mSel a.val) (weight a.val) Qη)
  obtain ⟨hFin,hDef⟩ := actual_native_closed_weighted_line_HOne_defect
    Kη K Qη hQη hJet hOld hFla
  let _ : Module.Finite Kη (Cohomology (siteTensor Qη K.sheaf) 1) := hFin
  change Module.Finite Kη (Cohomology M 1) ∧
    Module.finrank Kη (Cohomology M 1) +
      Module.finrank Kη (LinearMap.range (nativeActualGroundSectionsMap Kη
        (nativePushPullLineUnit K.subschemeι Qη))) = ∑ a ∈ s, BiranII.tri (weight a)
  refine ⟨Module.Finite.equiv e.symm,?_⟩
  rw [e.finrank_eq,hDef,hZero,zero_add,hLen]
end
end BiranII.OriginalSecondFormalGenericPlaneHOneDefect
