import BiranIIOriginalSecondPhysicalAttachingFactorTrace
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
import Mathlib.Algebra.Category.ModuleCat.Presheaf.PushforwardZeroMonoidal

/-! Tensor restriction only along the literal inclusion of an open in a scheme.
This avoids arbitrary closed-immersion base-change or monoidal pullback machinery. -/
namespace BiranII.LiteralOpenTensorRestriction
open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

variable {X : Scheme.{u}} (U : X.Opens)

private abbrev literalTopology (T : Scheme.{u}) :=
  Opens.grothendieckTopology ↥T

private abbrev literalPushedRing :
    Sheaf (literalTopology U.toScheme) RingCat.{u} :=
  (U.ι.opensFunctor.sheafPushforwardContinuous RingCat.{u}
    (literalTopology U.toScheme) (literalTopology X)).obj X.ringCatSheaf

private abbrev literalPlainPush : X.Modules ⥤ U.toScheme.Modules :=
  SheafOfModules.pushforward (J := literalTopology U.toScheme)
    (K := literalTopology X) (F := U.ι.opensFunctor)
    (S := U.toScheme.ringCatSheaf) (R := X.ringCatSheaf)
    (show U.toScheme.ringCatSheaf ⟶ literalPushedRing U from 𝟙 U.toScheme.ringCatSheaf)

private theorem opensCoeffIdentity :
    (show U.toScheme.presheaf ⟶ U.ι.opensFunctor.op ⋙ X.presheaf from
      { app V := (U.ι.appIso V.unop).inv }) = 𝟙 U.toScheme.presheaf := by
  ext1
  funext V
  change (U.ι.appIso V.unop).inv = 𝟙 _
  rw [Scheme.Opens.ι_appIso, Iso.refl_inv]
  rfl

private def actualOpensRestrictIsoPlainPush :
    Scheme.Modules.restrictFunctor U.ι ≅ literalPlainPush U := by
  unfold Scheme.Modules.restrictFunctor literalPlainPush
  apply SheafOfModules.pushforwardCongr
  let r : (U.toScheme.presheaf ⟶ U.ι.opensFunctor.op ⋙ X.presheaf) →
      (U.toScheme.ringCatSheaf ⟶ literalPushedRing U) := fun α =>
    ⟨Functor.whiskerRight α (forget₂ CommRingCat RingCat.{u})⟩
  exact congrArg r (opensCoeffIdentity U)

def actualLiteralOpenRestrictTensorIso (M N : X.Modules) :
    (Scheme.Modules.restrictFunctor U.ι).obj (TauCeti.SheafOfModules.tensorProduct X.sheaf M N) ≅
      TauCeti.SheafOfModules.tensorProduct U.toScheme.sheaf
        ((Scheme.Modules.restrictFunctor U.ι).obj M)
        ((Scheme.Modules.restrictFunctor U.ι).obj N) := by
  let T := U.toScheme
  let j := U.ι.opensFunctor
  let jP := PresheafOfModules.pushforward₀OfCommRingCat j X.presheaf
  let jS := literalPlainPush U
  let sX := PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)
  let sU := PresheafOfModules.sheafification (R := T.ringCatSheaf) (𝟙 T.ringCatSheaf.obj)
  let e : Scheme.Modules.restrictFunctor U.ι ≅ jS := actualOpensRestrictIsoPlainPush U
  have eSh : jS.obj (sX.obj (M.val ⊗ N.val)) ≅ sU.obj (jP.obj (M.val ⊗ N.val)) :=
    TauCeti.SheafOfModules.pushforwardSheafificationIso
      (J := literalTopology T) (K := literalTopology X) j X.ringCatSheaf (M.val ⊗ N.val)
  have eP : sU.obj (jP.obj (M.val ⊗ N.val)) ≅
      sU.obj ((jS.obj M).val ⊗ (jS.obj N).val) := by
    change sU.obj (jP.obj (M.val ⊗ N.val)) ≅ sU.obj (jP.obj M.val ⊗ jP.obj N.val)
    exact sU.mapIso (Functor.Monoidal.μIso jP M.val N.val).symm
  exact e.app (TauCeti.SheafOfModules.tensorProduct X.sheaf M N) ≪≫
    jS.mapIso (TauCeti.SheafOfModules.tensorProductIso X.sheaf M N) ≪≫ eSh ≪≫ eP ≪≫
    (TauCeti.SheafOfModules.tensorProductIso T.sheaf (jS.obj M) (jS.obj N)).symm ≪≫
    TauCeti.SheafOfModules.tensorProductCongrLeft T.sheaf (e.app M).symm ≪≫
    TauCeti.SheafOfModules.tensorProductCongrRight T.sheaf (e.app N).symm

end
end BiranII.LiteralOpenTensorRestriction
