import EPIPaperIScalarComponentBalance
import EPIPaperIScalarReadOnCompleteCurve

/-! Read a global scalar at either point over the same closed trait point. Only one of the points is used to detect equality globally. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open TauCeti Hartogs Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic EPI.Elliptic.Scalar
open scoped AlgebraicGeometry
universe u

open EPI.Incidence.Coble.Copies (SpecOf)
open Branch Lift
variable {K : Type u} [Field K]
    {X Y Z : Scheme.{u}} {M N F G : X.Modules} {U V : X.Opens}
    {q : Y ⟶ X} {p : SpecOf K ⟶ Y}
    {i : (pullback q).obj M ≅ (pullback q).obj N}
    {f : LineFrame M U} {g : LineFrame N U} {r : K}
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)
variable {D : TwoEnds K X Y Z} {a b a' b' : Bool → K}
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_tensorProduct)
variable {H J : LineBundleClass X}


theorem at_point_injective [IsAlgClosed K] [Y.Over (Spec (.of K))]
    [IsIntegral Y] [IsProper (Y ↘ Spec (.of K))] (p : SpecOf K ⟶ Y) :
    Function.Injective (at_point p) := by
  intro x y h
  apply point_detects_global p
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).hom).injective
  have e : p.appTop = p.appLE ⊤ ⊤ p.preimage_top.ge := (p.appLE_eq_app (U:=⊤)).symm
  rw [e]
  exact h

theorem at_point_constant [IsAlgClosed K] [Y.Over (Spec (.of K))]
    [IsIntegral Y] [IsProper (Y ↘ Spec (.of K))] {p₁ p₂ : SpecOf K ⟶ Y}
    (d : Y ⟶ Spec (.of (PowerSeries K)))
    (h₁ : p₁ ≫ d = Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K))))
    (h₂ : p₂ ≫ d = Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K))))
    (c : Γ(Y,⊤)) :
    at_point p₁ c = at_point p₂ c := by
  let r := PowerSeries.C (at_point p₁ c)
  have u (p : SpecOf K ⟶ Y)
      (h : p ≫ d = Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))) :
      at_point p (openCoeff d ⊤ r) = at_point p₁ c :=
    (trait_coeff p p.preimage_top.ge d PowerSeries.constantCoeff h r).trans
      (PowerSeries.constantCoeff_C _)
  have e := at_point_injective p₁ (u p₁ h₁)
  exact (u p₂ h₂).symm.trans (congrArg (at_point p₂) e)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
