import EPIActualNativeAffineIdealTilde
import EPIActualAffineTildePullbackThin
import EPIActualAffineQuotientIdealCotangentModule

/-! Literal native closed pullback of an affine ideal sheaf has the
associated sheaf of its actual conormal module. This is the native
module identification needed on the true selected first-family pair
charts; it uses the actual Spec of the quotient, not a model chosen
independently of the ideal. Frame and map naturality are subsequent
separate statements. -/
noncomputable section
namespace EPI.ActualNativeAffineClosedConormalTilde
open AlgebraicGeometry CategoryTheory Opposite
open EPI.ActualNativeAffineIdealTilde EPI.ActualAffineTildePullbackThin
open EPI.ActualAffineQuotientIdealCotangentModule
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {R : CommRingCat.{u}} (I : (Spec R).IdealSheafData) (J : Ideal R)
private abbrev Q := CommRingCat.of (R ⧸ J)
private abbrev q : R ⟶ Q J := CommRingCat.ofHom (Ideal.Quotient.mk J)
private abbrev f := Spec.map (q J)

/-- Associated sheaf of the exact native conormal module. -/
def actualNativeAffineClosedConormalTildeIso
    (hTop : J.map (algebraMap R Γ(Spec R, ⊤)) = I.sections ⊤) :
    (Scheme.Modules.pullback (f J)).obj I.sheaf ≅
      tilde (ModuleCat.of (Q J) J.Cotangent) :=
  (Scheme.Modules.pullback (f J)).mapIso (actualNativeAffineIdealIsoTilde I J hTop) ≪≫
    (actualTildeFunctorCompPullbackIso (q J)).app (ModuleCat.of R J) ≪≫
    (tilde.functor (Q J)).mapIso (actualExtendScalarsIdealCotangentIso J)

end EPI.ActualNativeAffineClosedConormalTilde
