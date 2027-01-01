import EPIActualPrincipalGenericFibre
import EPIActualSpecGlobalScalar
import EPIActualNativeHomRestrictLinear

/-! The actual generic open of a family over the complete DVR and
its actual coefficient map. No rational point model is substituted.
The coefficient in Γ(X,D) comes from the particular cartesian arrow. -/
namespace BiranII.NativeFormalGenericOpenCoefficients
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry.Scheme.Modules
open EPI.ActualPrincipalGenericFibre EPI.ActualSpecGlobalScalar EPI.ActualNativeHomScalar
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "A" => (PowerSeries k)
local notation "L" => (FractionRing (PowerSeries k))

theorem actual_native_formal_generic_open_coefficients
    {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of A))] :
    let D := X.basicOpen (baseRingToGlobalSections A X (PowerSeries.X : A))
    ∃ q : D.toScheme ⟶ Spec (CommRingCat.of L),
      IsPullback q D.ι (Spec.map (CommRingCat.ofHom (algebraMap A L)))
        (X ↘ Spec (CommRingCat.of A)) ∧
      ∀ a : A, D.topIso.hom (coefficient q (algebraMap A L a)) =
        (X.baseRingToStructurePresheaf A).app (op D) a := by
  let p := (X ↘ Spec (CommRingCat.of A))
  let τ := baseRingToGlobalSections A X (PowerSeries.X : A)
  let D := X.basicOpen τ
  let _ := powerSeries_fractionRing_isAway_X k
  obtain ⟨q,hq⟩ := basicOpen_isPullback_SpecMap_isAway p (S := L) (PowerSeries.X : A)
  refine ⟨q,hq,?_⟩
  intro a
  have h := RingHom.congr_fun (coefficient_comp q (algebraMap A L)) a
  change coefficient q (algebraMap A L a) =
    coefficient (q ≫ Spec.map (CommRingCat.ofHom (algebraMap A L))) a at h
  have h' : coefficient (D.ι ≫ p) a = D.ι.appTop (baseRingToGlobalSections A X a) := rfl
  have h₀ : coefficient q (algebraMap A L a) =
      D.topIso.inv (X.presheaf.map D.leTop.op (baseRingToGlobalSections A X a)) :=
    h.trans ((congrArg (fun f : D.toScheme ⟶ Spec (CommRingCat.of A) => coefficient f a) hq.w).trans
      (h'.trans (actual_open_ι_appTop_readback D (baseRingToGlobalSections A X a))))
  exact (congrArg D.topIso.hom.hom h₀).trans (D.topIso.inv_hom_id_apply _)
end
end BiranII.NativeFormalGenericOpenCoefficients
