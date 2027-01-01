import BiranIILiteralOpenTensorRestriction

/-! Name the existing independently verified literal-open tensor
comparison's exact factors. The comparison is not replaced: the
existing map is definitionally this chain, and only its coefficient
identity and component action are exposed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open AlgebraicGeometry.Scheme.Modules BiranII.LiteralOpenTensorRestriction
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPI.ActualLiteralOpenTensorChain
universe u
variable {X : Scheme.{u}} (U : X.Opens)

abbrev topo (T : Scheme.{u}) := Opens.grothendieckTopology ↥T
abbrev pushedRing : Sheaf (topo U.toScheme) RingCat.{u} :=
  (U.ι.opensFunctor.sheafPushforwardContinuous RingCat.{u} (topo U.toScheme) (topo X)).obj
    X.ringCatSheaf
abbrev plain : X.Modules ⥤ U.toScheme.Modules :=
  SheafOfModules.pushforward (J := topo U.toScheme) (K := topo X) (F := U.ι.opensFunctor)
    (S := U.toScheme.ringCatSheaf) (R := X.ringCatSheaf)
    (show U.toScheme.ringCatSheaf ⟶ pushedRing U from 𝟙 U.toScheme.ringCatSheaf)
abbrev pushRaw := PresheafOfModules.pushforward₀OfCommRingCat U.ι.opensFunctor X.presheaf
abbrev Sh (T : Scheme.{u}) := PresheafOfModules.sheafification (R := T.ringCatSheaf) (𝟙 T.ringCatSheaf.obj)

private theorem literalOpenCoefficients :
    (show U.toScheme.presheaf ⟶ U.ι.opensFunctor.op ⋙ X.presheaf from
      { app V := (U.ι.appIso V.unop).inv }) = 𝟙 U.toScheme.presheaf := by
  ext1
  funext V
  change (U.ι.appIso V.unop).inv = 𝟙 _
  rw [Scheme.Opens.ι_appIso, Iso.refl_inv]
  rfl

def coefficientIso : restrictFunctor U.ι ≅ plain U := by
  unfold restrictFunctor plain
  apply SheafOfModules.pushforwardCongr
  let r : (U.toScheme.presheaf ⟶ U.ι.opensFunctor.op ⋙ X.presheaf) →
      (U.toScheme.ringCatSheaf ⟶ pushedRing U) := fun α =>
    ⟨Functor.whiskerRight α (forget₂ CommRingCat RingCat.{u})⟩
  exact congrArg r (literalOpenCoefficients U)

/-- The true literal coefficient comparison does not change elements. -/
theorem coefficientIso_hom_on_section (M : X.Modules) (V : U.toScheme.Opens)
    (s : Γ(M.restrict U.ι,V)) :
    ((coefficientIso U).hom.app M).val.app (op V) s = s :=
  rfl

theorem coefficientIso_inv_on_section (M : X.Modules) (V : U.toScheme.Opens)
    (s : Γ((plain U).obj M,V)) :
    ((coefficientIso U).inv.app M).val.app (op V) s = s :=
  rfl

def sheafificationIso (M N : X.Modules) :
    (plain U).obj ((Sh X).obj (M.val ⊗ N.val)) ≅
      (Sh U.toScheme).obj ((pushRaw U).obj (M.val ⊗ N.val)) :=
  TauCeti.SheafOfModules.pushforwardSheafificationIso
    (J := topo U.toScheme) (K := topo X) U.ι.opensFunctor X.ringCatSheaf (M.val ⊗ N.val)

def presheafTensorIso (M N : X.Modules) :
    (Sh U.toScheme).obj ((pushRaw U).obj (M.val ⊗ N.val)) ≅
      (Sh U.toScheme).obj (((plain U).obj M).val ⊗ ((plain U).obj N).val) := by
  change (Sh U.toScheme).obj ((pushRaw U).obj (M.val ⊗ N.val)) ≅
    (Sh U.toScheme).obj ((pushRaw U).obj M.val ⊗ (pushRaw U).obj N.val)
  exact (Sh U.toScheme).mapIso (Functor.Monoidal.μIso (pushRaw U) M.val N.val).symm

def namedChain (M N : X.Modules) :
    (restrictFunctor U.ι).obj (TauCeti.SheafOfModules.tensorProduct X.sheaf M N) ≅
      TauCeti.SheafOfModules.tensorProduct U.toScheme.sheaf
        ((restrictFunctor U.ι).obj M) ((restrictFunctor U.ι).obj N) :=
  (coefficientIso U).app (TauCeti.SheafOfModules.tensorProduct X.sheaf M N) ≪≫
    (plain U).mapIso (TauCeti.SheafOfModules.tensorProductIso X.sheaf M N) ≪≫
    sheafificationIso U M N ≪≫ presheafTensorIso U M N ≪≫
    (TauCeti.SheafOfModules.tensorProductIso U.toScheme.sheaf ((plain U).obj M) ((plain U).obj N)).symm ≪≫
    TauCeti.SheafOfModules.tensorProductCongrLeft U.toScheme.sheaf ((coefficientIso U).app M).symm ≪≫
    TauCeti.SheafOfModules.tensorProductCongrRight U.toScheme.sheaf ((coefficientIso U).app N).symm

/-- This is the existing independent literal-open comparison, not
another chosen sheaf isomorphism. -/
theorem actualLiteralOpenRestrictTensorIso_eq_namedChain (M N : X.Modules) :
    actualLiteralOpenRestrictTensorIso U M N = namedChain U M N :=
  rfl

end EPI.ActualLiteralOpenTensorChain
