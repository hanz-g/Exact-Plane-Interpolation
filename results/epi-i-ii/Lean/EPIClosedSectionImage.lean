import EPIThickeningProjection
import BiranIINativeClosedLineSourceIso

/-! A central divisor and the same closed subscheme in the ambient
space. Both comparisons preserve the unit of pullback-pushforward. -/
namespace EPI.ExtRow.Thickening
open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineSourceIso
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X Y Z W : Scheme.{u}}

theorem change_source (f : Z ⟶ X) (j : W ⟶ X) (a : Z ≅ W) (h : a.hom ≫ j = f)
    (M : X.Modules) :
    ∃ e : nativePushPullLine f M ≅ nativePushPullLine j M,
      nativePushPullLineUnit f M ≫ e.hom = nativePushPullLineUnit j M := by
  subst f
  refine ⟨(nativeClosedLineIsoOfSourceIso a j M).symm,?_⟩
  rw [← nativeClosedLineIsoOfSourceIso_unit a j M,Category.assoc,Iso.symm_hom,
    Iso.hom_inv_id,Category.comp_id]

theorem push_cut (i : Y ⟶ X) (j : Z ⟶ Y) [IsClosedImmersion i] [IsClosedImmersion j]
    (M : X.Modules) :
    ∃ e : (pushforward i).obj (nativePushPullLine j ((pullback i).obj M)) ≅
        nativePushPullLine (j ≫ i).ker.subschemeι M,
      nativePushPullLineUnit i M ≫
        (pushforward i).map (nativePushPullLineUnit j ((pullback i).obj M)) ≫ e.hom =
        nativePushPullLineUnit (j ≫ i).ker.subschemeι M := by
  let f := j ≫ i
  let a := (pushforwardComp j i).app ((pullback j).obj ((pullback i).obj M)) ≪≫
    (pushforward f).mapIso ((pullbackComp j i).app M)
  obtain ⟨b,hb⟩ := change_source f f.ker.subschemeι (asIso f.toImage)
    (Scheme.Hom.toImage_imageι f) M
  refine ⟨a ≪≫ b,?_⟩
  rw [Iso.trans_hom,← Category.assoc,← Category.assoc]
  have h : nativePushPullLineUnit i M ≫
      (pushforward i).map (nativePushPullLineUnit j ((pullback i).obj M)) ≫ a.hom =
        nativePushPullLineUnit f M := nativePushPullLineCompositeRestriction_unit i j M
  rw [Category.assoc _ _ a.hom,h,hb]

theorem exact_transport {C : Type u} [Category C] [Abelian C]
    {A B B' D D' : C} (s : A ⟶ B) (q : B ⟶ D) (w : s ≫ q = 0)
    (h : (ShortComplex.mk s q w).Exact) [Mono s] (l : B' ≅ B) (r : D ≅ D')
    (ep : Epi (l.hom ≫ q ≫ r.hom)) :
    ∃ z, (ShortComplex.mk (s ≫ l.inv) (l.hom ≫ q ≫ r.hom) z).ShortExact := by
  have z : (s ≫ l.inv) ≫ l.hom ≫ q ≫ r.hom = 0 := by
    rw [Category.assoc,l.inv_hom_id_assoc,← Category.assoc,w,Limits.zero_comp]
  let S := ShortComplex.mk s q w
  let T := ShortComplex.mk (s ≫ l.inv) (l.hom ≫ q ≫ r.hom) z
  have a : S ≅ T := ShortComplex.isoMk (Iso.refl _) l.symm r (Category.id_comp _)
    (l.inv_hom_id_assoc _)
  exact ⟨z,ShortComplex.ShortExact.mk' (ShortComplex.exact_of_iso a h)
    (inferInstanceAs (Mono (s ≫ l.inv))) ep⟩

end
end EPI.ExtRow.Thickening
