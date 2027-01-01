import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-! Canonical constant source of the actual quotient-bundle maps in
Paper II Lemma 2.5. The same source vector is followed through the
genuine composable parameter maps; no separately chosen point frame
or abstract compatibility hypothesis is used. -/
namespace BiranII.NativeConstantBundlePointFrame
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

/-- The actual constant finite locally free bundle on a parameter
scheme, obtained by pulling back the affine tilde of the ground module. -/
def nativeConstantBundle {R : CommRingCat.{u}} {T : Scheme.{u}}
    (p : T ⟶ Spec R) (V : ModuleCat.{u} R)
    [Module.Finite R V] [Module.Projective R V] : FiniteLocallyFreeSheaf T :=
  (FiniteLocallyFreeSheaf.pullback p).obj
    ⟨tilde V,(isFiniteLocallyFree_tilde_iff V).mpr ⟨inferInstance,inferInstance⟩⟩

@[simp]
theorem nativeConstantBundle_obj {R : CommRingCat.{u}} {T : Scheme.{u}}
    (p : T ⟶ Spec R) (V : ModuleCat.{u} R)
    [Module.Finite R V] [Module.Projective R V] :
    (nativeConstantBundle p V).obj = (Scheme.Modules.pullback p).obj (tilde V) :=
  rfl

/-- Canonical and natural recovery of the ground module at any actual
section of the parameter structure map. -/
def nativeConstantFibreNatIso {R : CommRingCat.{u}} {T : Scheme.{u}}
    {p : T ⟶ Spec R} {q : Spec R ⟶ T} (h : q ≫ p = 𝟙 (Spec R)) :
    ((tilde.functor R ⋙ (Scheme.Modules.pullback p ⋙ Scheme.Modules.pullback q)) ⋙
      moduleSpecΓFunctor (R := R)) ≅ 𝟭 (ModuleCat.{u} R) :=
  Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft (tilde.functor R) (pullbackCompIsoId h) ≪≫
      Functor.rightUnitor (tilde.functor R))
    (moduleSpecΓFunctor (R := R)) ≪≫ (tilde.toTildeΓNatIso (R := R)).symm

/-- For a genuine composite section, the canonical constant-source
identification is the same via either parameter factorization. This
is the direct inverse form of the official pullback coherence,
needed before evaluating a nonconstant quotient bundle. -/
theorem actual_native_constant_fibre_composite_section
    {B T S : Scheme.{u}} {r : B ⟶ T} {m : T ⟶ S}
    {p : S ⟶ B} {p' : T ⟶ B}
    (hm : m ≫ p = p') (hr : r ≫ p' = 𝟙 B)
    (hs : (r ≫ m) ≫ p = 𝟙 B) (M : B.Modules) :
    (pullbackCompIsoId hr).inv.app M ≫
      (Scheme.Modules.pullback r).map ((Scheme.Modules.pullbackComp m p ≪≫
        Scheme.Modules.pullbackCongr hm).inv.app M) ≫
      (Scheme.Modules.pullbackComp r m).hom.app ((Scheme.Modules.pullback p).obj M) =
    (pullbackCompIsoId hs).inv.app M := by
  let e := (Scheme.Modules.pullbackComp m p ≪≫ Scheme.Modules.pullbackCongr hm).app M
  let C := (Scheme.Modules.pullbackComp r m).symm.app
      ((Scheme.Modules.pullback p).obj M) ≪≫
    (Scheme.Modules.pullback r).mapIso e ≪≫ (pullbackCompIsoId hr).app M
  have hL : (Scheme.Modules.pullbackComp m p).inv.app M ≫
      (Scheme.Modules.pullback m).map (𝟙 ((Scheme.Modules.pullback p).obj M)) ≫ e.hom =
      (Scheme.Modules.pullbackCongr hm).hom.app M ≫
        (Scheme.Modules.pullback p').map (𝟙 M) ≫
          𝟙 ((Scheme.Modules.pullback p').obj M) := by
    simp [e]
  have hc := pullbackCompIsoId_inv_app_comp_pullback_map_eq hm hr hs
    (𝟙 M) (𝟙 ((Scheme.Modules.pullback p).obj M)) e.hom
    (𝟙 ((Scheme.Modules.pullback p').obj M)) hL
  simp only [IsIso.inv_id,Category.comp_id] at hc
  change (pullbackCompIsoId hs).inv.app M ≫
    (Scheme.Modules.pullback (r ≫ m)).map (𝟙 ((Scheme.Modules.pullback p).obj M)) ≫
    (Scheme.Modules.pullbackComp r m).inv.app ((Scheme.Modules.pullback p).obj M) ≫
    (Scheme.Modules.pullback r).map e.hom ≫ (pullbackCompIsoId hr).hom.app M =
      𝟙 M at hc
  have hId : (Scheme.Modules.pullback (r ≫ m)).map
      (𝟙 ((Scheme.Modules.pullback p).obj M)) =
      𝟙 ((Scheme.Modules.pullback (r ≫ m)).obj ((Scheme.Modules.pullback p).obj M)) :=
    (Scheme.Modules.pullback (r ≫ m)).map_id _
  rw [hId] at hc
  have hC : (pullbackCompIsoId hs).inv.app M ≫ C.hom = 𝟙 M := by
    let t : (Scheme.Modules.pullback (r ≫ m)).obj
        ((Scheme.Modules.pullback p).obj M) ⟶ M :=
      (Scheme.Modules.pullbackComp r m).inv.app ((Scheme.Modules.pullback p).obj M) ≫
        (Scheme.Modules.pullback r).map e.hom ≫ (pullbackCompIsoId hr).hom.app M
    change (pullbackCompIsoId hs).inv.app M ≫ t = 𝟙 M
    have ht : (pullbackCompIsoId hs).inv.app M ≫ (𝟙 _ ≫ t) = 𝟙 M := hc
    exact (congrArg (fun a => (pullbackCompIsoId hs).inv.app M ≫ a)
      (Category.id_comp t)).symm.trans ht
  have hInv : C.inv = (pullbackCompIsoId hs).inv.app M := by
    apply (cancel_mono C.hom).1
    rw [hC]
    exact C.inv_hom_id
  change ((pullbackCompIsoId hr).inv.app M ≫
      (Scheme.Modules.pullback r).map e.inv) ≫
        (Scheme.Modules.pullbackComp r m).hom.app ((Scheme.Modules.pullback p).obj M) =
      (pullbackCompIsoId hs).inv.app M at hInv
  change (pullbackCompIsoId hr).inv.app M ≫
      (Scheme.Modules.pullback r).map e.inv ≫
        (Scheme.Modules.pullbackComp r m).hom.app ((Scheme.Modules.pullback p).obj M) =
      (pullbackCompIsoId hs).inv.app M
  exact (Category.assoc _ _ _).symm.trans hInv

end
end BiranII.NativeConstantBundlePointFrame
