import EPIActualNativeGlobalDenominator
import EPIActualPowerDenominatorLocalization
import EPIActualPrincipalGenericFibre
import BiranIINativeGroundSectionsKernel

/-! Fraction-field base change of true native global sections over
the actual open where X is inverted. The compatible fraction
coefficient hom is the one on that same open; no geometry
or finite-generation assumption is replaced. -/
namespace BiranII.NativeLineGenericSectionsFraction
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeDenseFrame EPI.ActualNativeGlobalDenominator
open EPI.ActualPowerDenominatorLocalization EPI.ActualPrincipalGenericFibre
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "A" => (PowerSeries k)
local notation "L" => (FractionRing (PowerSeries k))

theorem actual_native_line_generic_sections_fractionBaseChange
    {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of A))]
    [IsIntegral X] [CompactSpace X] (M : X.Modules) (hM : HasNativeCofinalFrames M)
    (hD : ((X.basicOpen (baseRingToGlobalSections A X (PowerSeries.X : A)) : X.Opens) :
      Set X).Nonempty)
    (φ : L →+* Γ(X,X.basicOpen (baseRingToGlobalSections A X (PowerSeries.X : A))))
    (hφ : ∀ a : A, φ (algebraMap A L a) =
      (X.baseRingToStructurePresheaf A).app
        (op (X.basicOpen (baseRingToGlobalSections A X (PowerSeries.X : A)))) a) :
    let D := X.basicOpen (baseRingToGlobalSections A X (PowerSeries.X : A))
    letI : Module L Γ(M,D) := Module.compHom Γ(M,D) φ
    ∃ e : L ⊗[A] Γ(M,⊤) ≃ₗ[L] Γ(M,D),
      ∀ (z : L) (s : Γ(M,⊤)), e (z ⊗ₜ[A] s) = z • M.presheaf.map D.leTop.op s := by
  let τ : Γ(X,⊤) := baseRingToGlobalSections A X (PowerSeries.X : A)
  let D := X.basicOpen τ
  let _ : Module L Γ(M,D) := Module.compHom Γ(M,D) φ
  let _ : Module A Γ(M,D) := sectionsBaseModule A M D
  let _ : IsScalarTower A L Γ(M,D) := IsScalarTower.of_algebraMap_smul fun a x => by
      change φ (algebraMap A L a) • x = (X.baseRingToStructurePresheaf A).app (op D) a • x
      rw [hφ a]
  let _ := powerSeries_fractionRing_isAway_X k
  let f : Γ(M,⊤) →ₗ[A] Γ(M,D) :=
    (((sectionsBasePresheafFunctor A).obj M).map D.leTop.op).hom.comp
      (globalSectionsLinearEquivSectionsBaseTop A M).toLinearMap
  have hf : ∀ s : Γ(M,⊤), f s = M.presheaf.map D.leTop.op s := fun _ => rfl
  let P (U : X.Opens) : Prop := ∀ h : U ≤ ⊤, Function.Injective
    (M.presheaf.map (homOfLE h).op)
  have hP : P (⊤ ⊓ D) := fun _ =>
    restriction_injective_to_dense_open M hM D ⊤ hD
  have hInj : Function.Injective f := (show P D from (top_inf_eq D) ▸ hP) le_top
  have hn (s : Γ(M,D)) : ∃ (n : ℕ) (a : Γ(M,⊤)), (PowerSeries.X : A)^n • s = f a := by
    obtain ⟨n,a,ha⟩ := exists_actual_global_numerator M hM τ hD s
    refine ⟨n,a,?_⟩
    change ((X.baseRingToStructurePresheaf A).app (op D)) ((PowerSeries.X : A)^n) • s = f a
    have hp : (X.baseRingToStructurePresheaf A).app (op D) ((PowerSeries.X : A)^n) =
        (X.presheaf.map D.leTop.op τ)^n :=
      map_pow ((X.baseRingToStructurePresheaf A).app (op D)).hom (PowerSeries.X : A) n
    exact (congrArg (fun r : Γ(X,D) => r • s) hp).trans (ha.symm.trans (hf a).symm)
  let E : L ⊗[A] Γ(M,⊤) ≃ₗ[L] Γ(M,D) :=
    tensorEquiv_of_injective_of_numerators (PowerSeries.X : A) f hInj hn
  exact ⟨E,fun z s => tensorEquiv_of_injective_of_numerators_tmul
    (PowerSeries.X : A) f hInj hn z s⟩
end
end BiranII.NativeLineGenericSectionsFraction
