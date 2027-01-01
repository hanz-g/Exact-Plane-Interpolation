import EPIClosedSectionImage
import EPIExtensionMiddle

/-! A short exact sequence on the actual conormal of the closed
subscheme of the ambient first-order space, with its boundary value.
The equality on both ends is part of the conclusion. -/
namespace EPI.ActualNormalConnecting.LineExtension
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ExtRow
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {Z X : Scheme.{u}} {A U : X.Modules} {ε : Γ(X, ⊤)}
  (T : Thickening ε U) (g : Z ⟶ X) (D : ExtRow A A) (b : U ⟶ A)
  (L : InvertibleSheaf Z) (r : (pullback g).obj A ≅ L.obj.dual)

def Compared (f : (pullback g).obj (D.along b).E ≅ (twist L).obj (conormalAlong g.ker g))
    (i : unitLine Z ⟶ conormalAlong g.ker g) (p : conormalAlong g.ker g ⟶ L.obj) : Prop :=
  (pullback g).map (D.along b).i ≫ f.hom =
    (r.hom ≫ (unitor L).inv) ≫ (twist L).map i ∧
  f.hom ≫ (twist L).map p ≫ (back g L).hom ≫ (pullback g).map T.p =
    (pullback g).map (D.along b).p

variable (hD : globalSectionsSmul D.E ε = D.p ≫ D.i)
  (hg : g.appTop ε = 0)
  (hb : (pullback g).map b = 0)

include T hD hg hb in
theorem on_conormal
    (f : (pullback g).obj (D.along b).E ≅ (twist L).obj (conormalAlong g.ker g)) :
    ∃ (i : unitLine Z ⟶ conormalAlong g.ker g) (p : conormalAlong g.ker g ⟶ L.obj)
      (w : i ≫ p = 0) (h : (ShortComplex.mk i p w).ShortExact),
      Compared T g D b L r f i p ∧
      reduced D (T.p ≫ b) g L r.hom = value L ⟨_,i,p,w,h⟩ := by
  obtain ⟨R,⟨e,hi,hp⟩,_⟩ := from_ideal T D b g L r hD hg hb
  let a := f.symm ≪≫ e
  obtain ⟨i,p,w,h,v,q⟩ := R.middle (twist L) a
  have he : f.hom ≫ a.hom = e.hom := f.hom_inv_id_assoc _
  have k : Compared T g D b L r f i p := by
    constructor
    · apply (cancel_mono a.hom).mp
      rw [Category.assoc,he,Category.assoc,v,hi]
    · rw [← q,Category.assoc,← Category.assoc f.hom,he,hp]
  refine ⟨i,p,w,h,k,?_⟩
  exact ideal_class T D b g L r hg _ ⟨f,k⟩

/-- No extra equation on the zero scheme is needed. The left triangle
for the adjunction retracts the pulled-back composite. -/
theorem section_zero {Y : Scheme.{u}} (g : Y ⟶ X)
    (q : A ⟶ nativePushPullLine g D.E) (hq : D.p ≫ q = nativePushPullLineUnit g D.E)
    (w : b ≫ q = 0) : (pullback g).map b = 0 := by
  let c := (pullbackPushforwardAdjunction g).counit.app ((pullback g).obj D.E)
  have h : (pullback g).map q ≫ c ≫ (pullback g).map D.p = 𝟙 _ := by
    apply (cancel_epi ((pullback g).map D.p)).mp
    rw [← Category.assoc,← Functor.map_comp,hq,Category.comp_id]
    exact (pullbackPushforwardAdjunction g).left_triangle_components_assoc D.E _
  have hm : Mono ((pullback g).map q) := mono_of_mono_fac h
  apply (cancel_mono ((pullback g).map q)).mp
  rw [← Functor.map_comp,w,Functor.map_zero,Limits.zero_comp]

include hD hg in
theorem first_order_conormal [IsClosedImmersion g] (hE : HasNativeCofinalFrames D.E)
    (q : A ⟶ nativePushPullLine g.ker.subschemeι D.E)
    (hq : D.p ≫ q = nativePushPullLineUnit g.ker.subschemeι D.E)
    (w : b ≫ q = 0) (h : (ShortComplex.mk b q w).ShortExact) :
    ∃ (e : (D.along b).E ≅ siteTensor D.E g.ker.sheaf)
      (i : unitLine Z ⟶ conormalAlong g.ker g) (p : conormalAlong g.ker g ⟶ L.obj)
      (z : i ≫ p = 0) (k : (ShortComplex.mk i p z).ShortExact),
      e.hom ≫ nativeIdealLineMultiplication g.ker D.E = Limits.pullback.fst D.p b ∧
      Compared T g D b L r (ambient_conormal g.ker D b g L r e hD hg) i p ∧
      reduced D (T.p ≫ b) g L r.hom = value L ⟨_,i,p,z,k⟩ := by
  obtain ⟨a,ha⟩ := Thickening.change_source g g.ker.subschemeι (asIso g.toImage)
    (Scheme.Hom.toImage_imageι g) D.E
  have hb : (pullback g).map b = 0 :=
    section_zero D b g (q ≫ a.inv)
      (by rw [← Category.assoc,hq,← ha,Category.assoc,Iso.hom_inv_id,Category.comp_id])
      (by rw [← Category.assoc,w,Limits.zero_comp])
  obtain ⟨e,he⟩ := ambient g.ker D b hE q hq w h
  obtain ⟨i,p,z,k,c,v⟩ := on_conormal T g D b L r hD hg hb (ambient_conormal g.ker D b g L r e hD hg)
  exact ⟨e,i,p,z,k,he,c,v⟩

end
end EPI.ActualNormalConnecting.LineExtension
