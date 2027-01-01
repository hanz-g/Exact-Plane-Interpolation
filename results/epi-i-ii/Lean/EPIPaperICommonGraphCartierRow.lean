import EPIEllipticExtensionCartierAuxiliary
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

/-! A doubled Cartier divisor gives a row with specified line terms and fixed determinant. -/

namespace EPI.FastChain
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {I J : X.IdealSheafData} {B D L N M : InvertibleSheaf X}

section
/-! An extension of line bundles with a prescribed relation over an arbitrary closed Cartier subscheme. -/
def reduceRow (J : X.IdealSheafData) (L : InvertibleSheaf X) :
    ExtRow (L.obj ⊗ J.sheaf) (L.obj ⊗ J.pushforwardSubscheme) :=
  ExtRow.repack _ (J.shortExact_tensor_toPushforwardSubscheme L.obj) (Iso.refl _)
    (ρ_ L.obj)

def reduceIso (J : X.IdealSheafData) (L : InvertibleSheaf X) :
    L.obj ⊗ J.pushforwardSubscheme ≅
      (pushforward J.subschemeι).obj ((Scheme.Modules.pullback J.subschemeι).obj L.obj) := by
  let _ : IsIso (J.tensorPushforwardSubschemeHom L.obj) :=
    J.isIso_tensorPushforwardSubschemeHom ((InvertibleSheaf.toFiniteLocallyFree X).obj L)
  exact asIso (J.tensorPushforwardSubschemeHom L.obj)

theorem reduce_unit (J : X.IdealSheafData) (L : InvertibleSheaf X) :
    (reduceRow J L).p ≫ (reduceIso J L).hom =
      (pullbackPushforwardAdjunction J.subschemeι).unit.app L.obj :=
  (Category.assoc _ _ _).trans (J.tensorPushforwardSubschemeHom_unit L.obj)

abbrev onCut (J : X.IdealSheafData) (L : InvertibleSheaf X) :=
  (Scheme.Modules.pullback J.subschemeι).obj L.obj

def moduloMap (J : X.IdealSheafData) (L N : InvertibleSheaf X)
    (f : onCut J N ⟶ onCut J L) : N.obj ⟶ L.obj ⊗ J.pushforwardSubscheme :=
  (pullbackPushforwardAdjunction J.subschemeι).unit.app N.obj ≫
    (pushforward J.subschemeι).map f ≫ (reduceIso J L).inv

def graphRow (J : X.IdealSheafData) (L N : InvertibleSheaf X)
    (f : onCut J N ⟶ onCut J L) : ExtRow (L.obj ⊗ J.sheaf) N.obj :=
  (reduceRow J L).along (moduloMap J L N f)
end

section
/-! A pair of maps lifts uniquely exactly when its restrictions satisfy the specified linear relation. -/
variable {W : X.Modules} (f : onCut J N ⟶ onCut J L)

def otherArrow (J : X.IdealSheafData) (L N : InvertibleSheaf X)
    (f : onCut J N ⟶ onCut J L) : (graphRow J L N f).E ⟶ L.obj :=
  pullback.fst (reduceRow J L).p (moduloMap J L N f)

theorem graph_compare (a : W ⟶ N.obj) (b : W ⟶ L.obj) :
    b ≫ (reduceRow J L).p = a ≫ moduloMap J L N f ↔
    (Scheme.Modules.pullback J.subschemeι).map b =
      (Scheme.Modules.pullback J.subschemeι).map a ≫ f := by
  let q : L.obj ⟶ L.obj ⊗ J.pushforwardSubscheme := (reduceRow J L).p
  have eq : q ≫ (reduceIso J L).hom =
      (pullbackPushforwardAdjunction J.subschemeι).unit.app L.obj := reduce_unit J L
  change b ≫ q = _ ↔ _
  rw [← cancel_mono (reduceIso J L).hom]
  simp only [Category.assoc,moduloMap,eq,Iso.inv_hom_id,Category.comp_id]
  let A := pullbackPushforwardAdjunction J.subschemeι
  rw [← (A.homEquiv W (onCut J L)).injective.eq_iff,
    Adjunction.homEquiv_unit,Adjunction.homEquiv_unit,Functor.map_comp]
  change b ≫ A.unit.app _ = a ≫ A.unit.app _ ≫ _ ↔
    A.unit.app W ≫ ((Scheme.Modules.pullback J.subschemeι) ⋙ pushforward J.subschemeι).map b =
    A.unit.app W ≫ ((Scheme.Modules.pullback J.subschemeι) ⋙ pushforward J.subschemeι).map a ≫ _
  rw [← A.unit.naturality,← Category.assoc (A.unit.app W),← A.unit.naturality,
    Functor.id_map,Functor.id_map,Category.assoc]

theorem graph_represent (a : W ⟶ N.obj) (b : W ⟶ L.obj) :
    (∃! e : W ⟶ (graphRow J L N f).E,
      e ≫ (graphRow J L N f).p = a ∧ e ≫ otherArrow J L N f = b) ↔
    (Scheme.Modules.pullback J.subschemeι).map b =
      (Scheme.Modules.pullback J.subschemeι).map a ≫ f := by
  rw [← graph_compare]
  constructor
  · rintro ⟨e,⟨rfl,rfl⟩,_⟩
    erw [Category.assoc,Category.assoc]
    exact congrArg (e ≫ ·) (pullback.condition (f:=(reduceRow J L).p)
      (g:=moduloMap J L N f))
  intro h
  refine ⟨pullback.lift b a h,⟨pullback.lift_snd ..,pullback.lift_fst ..⟩,?_⟩
  intro y hy
  exact pullback.hom_ext (hy.2.trans (pullback.lift_fst ..).symm)
    (hy.1.trans (pullback.lift_snd ..).symm)
end

section
/-! Identification of the kernel line for a doubled pole, with determinant fixed on the whole scheme. -/
variable (c : I.IsEffectiveCartier)

abbrev posLine (c : I.IsEffectiveCartier) (L : InvertibleSheaf X) :=
  L ⊗ c.toInvertibleSheaf.dual

abbrev negLine (c : I.IsEffectiveCartier) (L : InvertibleSheaf X) :=
  L ⊗ c.toInvertibleSheaf

def doubleIdeal (c : I.IsEffectiveCartier) :
    I.sheaf ⊗ I.sheaf ≅ (I*I).sheaf :=
  let _ := I.isIso_sheafMul c
  asIso (I.sheafMul I)

def doubleKernel (c : I.IsEffectiveCartier) (D : InvertibleSheaf X) :
    (negLine c D).obj ≅ (posLine c D).obj ⊗ (I*I).sheaf :=
  let H := c.toInvertibleSheaf
  let e : H.dual.obj ⊗ I.sheaf ≅ 𝟙_ X.Modules :=
    β_ H.dual.obj H.obj ≪≫ H.evaluationDualIso
  let ch : D.obj ⊗ H.dual.obj ⊗ I.sheaf ≅ D.obj :=
    whiskerLeftIso _ e ≪≫ ρ_ D.obj
  whiskerRightIso (ch.symm ≪≫ (α_ D.obj H.dual.obj I.sheaf).symm) I.sheaf ≪≫
    α_ (posLine c D).obj I.sheaf I.sheaf ≪≫ whiskerLeftIso _ (doubleIdeal c)

def graphDet (c : I.IsEffectiveCartier) (D B : InvertibleSheaf X) :
    (negLine c D).obj ⊗ (posLine c B).obj ≅ D.obj ⊗ B.obj :=
  let H := c.toInvertibleSheaf
  α_ D.obj H.obj (B.obj ⊗ H.dual.obj) ≪≫
    whiskerLeftIso D.obj ((α_ H.obj B.obj H.dual.obj).symm ≪≫
      whiskerRightIso (β_ H.obj B.obj) H.dual.obj ≪≫ α_ B.obj H.obj H.dual.obj ≪≫
      whiskerLeftIso B.obj H.evaluationDualIso ≪≫ ρ_ B.obj)
end

section
/-! The global extension with its actual subline and its exact universal restriction criterion. -/
variable (c : I.IsEffectiveCartier)
  (f : onCut (I*I) (posLine c B) ⟶ onCut (I*I) (posLine c D))

def prescribedRow (c : I.IsEffectiveCartier) (D B : InvertibleSheaf X)
    (f : onCut (I*I) (posLine c B) ⟶ onCut (I*I) (posLine c D)) :
    ExtRow (negLine c D).obj (posLine c B).obj :=
  let G := graphRow (I*I) (posLine c D) (posLine c B) f
  ExtRow.repack G.sc G.short (doubleKernel c D) (Iso.refl _)

theorem prescribed_proj :
    (prescribedRow c D B f).p = (graphRow (I*I) (posLine c D) (posLine c B) f).p := by
  let G := graphRow (I*I) (posLine c D) (posLine c B) f
  exact Category.id_comp G.p

def projectionD : (prescribedRow c D B f).E ⟶ (posLine c D).obj :=
  otherArrow (I*I) (posLine c D) (posLine c B) f

theorem prescribed_relation {W : X.Modules}
    (a : W ⟶ (posLine c B).obj) (b : W ⟶ (posLine c D).obj) :
    (∃! e : W ⟶ (prescribedRow c D B f).E,
      e ≫ (prescribedRow c D B f).p = a ∧ e ≫ projectionD c f = b) ↔
    (Scheme.Modules.pullback (I*I).subschemeι).map b =
      (Scheme.Modules.pullback (I*I).subschemeι).map a ≫ f := by
  rw [prescribed_proj]
  exact graph_represent f a b

def companion (M B : InvertibleSheaf X) := M ⊗ B.dual

def prescribed_det (c : I.IsEffectiveCartier) (M B : InvertibleSheaf X) :
    (negLine c (companion M B)).obj ⊗ (posLine c B).obj ≅ M.obj :=
  graphDet c _ _ ≪≫ α_ M.obj B.dual.obj B.obj ≪≫
    whiskerLeftIso _ (β_ _ _ ≪≫ B.evaluationDualIso) ≪≫ ρ_ _
end

end
end EPI.FastChain
