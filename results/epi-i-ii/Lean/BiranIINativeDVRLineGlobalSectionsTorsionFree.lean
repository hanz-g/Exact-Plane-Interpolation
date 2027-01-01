import EPIActualNativeGlobalDenominator
import EPIActualPrincipalGenericFibre
import TauCeti.AlgebraicGeometry.Modules.Sections
import Mathlib.Algebra.Module.Torsion.Basic

/-! Actual global sections on an integral line-bearing scheme inject
into its true dense generic-open sections with the same coefficient
field, giving torsion-freeness over the DVR. -/
namespace BiranII.NativeDVRLineGlobalSectionsTorsionFree
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeDenseFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "A" => (PowerSeries k)
local notation "L" => (FractionRing (PowerSeries k))

theorem actual_native_line_global_sections_DVR_torsionFree
    {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of A))] [IsIntegral X]
    (M : X.Modules) (hM : HasNativeCofinalFrames M)
    (hD : ((X.basicOpen (baseRingToGlobalSections A X (PowerSeries.X : A)) : X.Opens) :
      Set X).Nonempty)
    (φ : L →+* Γ(X,X.basicOpen (baseRingToGlobalSections A X (PowerSeries.X : A))))
    (hφ : ∀ a : A, φ (algebraMap A L a) =
      (X.baseRingToStructurePresheaf A).app
        (op (X.basicOpen (baseRingToGlobalSections A X (PowerSeries.X : A)))) a) :
    Module.IsTorsionFree A Γ(M,⊤) := by
  let τ : Γ(X,⊤) := baseRingToGlobalSections A X (PowerSeries.X : A)
  let D := X.basicOpen τ
  let _ : Module L Γ(M,D) := Module.compHom Γ(M,D) φ
  let P (V : X.Opens) : Prop := ∀ hV : V ≤ ⊤,
    Function.Injective (M.presheaf.map (homOfLE hV).op)
  have hP : P (⊤ ⊓ D) := fun _ =>
    restriction_injective_to_dense_open M hM D ⊤ hD
  have hInj := (show P D from (top_inf_eq D) ▸ hP) le_top
  apply Module.isTorsionFree_iff_smul_eq_zero.mpr
  intro a s hs
  by_cases h : a = 0
  · exact Or.inl h
  · apply Or.inr
    let v := M.presheaf.map D.leTop.op s
    have hL : (algebraMap A L a) • v = 0 := by
      change φ (algebraMap A L a) • v = 0
      rw [hφ a]
      have hs' : baseRingToGlobalSections A X a • s = 0 :=
        (base_smul_globalSections A X M a s).symm.trans hs
      exact (M.map_smul D.leTop (baseRingToGlobalSections A X a) s).symm.trans
        ((congrArg (M.presheaf.map D.leTop.op).hom hs').trans (map_zero _))
    have ha : algebraMap A L a ≠ 0 := fun ha => h
      ((IsFractionRing.injective A L) (ha.trans (map_zero _).symm))
    have hv : v = 0 := (smul_eq_zero.mp hL).resolve_left ha
    exact hInj (hv.trans (map_zero _).symm)
end
end BiranII.NativeDVRLineGlobalSectionsTorsionFree
