import EPIFibreParameter
import EPIConormalFirstOrderRow

/-! Work on the original central curve. Its conormal in the thickening
is the pullback of the kernel ideal of the composite immersion. -/
namespace EPI.ActualNormalConnecting.Realized
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ExtRow EPI.ExtRow.Thickening LineExtension
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}}
  [Y.Over (Spec (CommRingCat.of k))] (i : Y ⟶ X) {ε : Γ(X, ⊤)}
  (T : Thickening ε (central i)) (M : InvertibleSheaf X)
  (C : Realized k ((pullback i).obj M.obj))

abbrev inside := C.ideal.subschemeι ≫ i

abbrev actualConormal := conormalAlong (inside i M C).ker (inside i M C)

abbrev sectionArrow : line Y ⟶ (pullback i).obj M.obj :=
  ((pullback i).obj M.obj).unitHomEquivTop.symm C.section₀

abbrev imageArrow := lift_equation i M (sectionArrow i M C)

include T in
theorem parameter_zero : (inside i M C).appTop ε = 0 := by
  rw [inside,Scheme.Hom.comp_appTop,ConcreteCategory.comp_apply,central_zero i T,map_zero]

def coefficientIso :
    (pullback (inside i M C)).obj (M.obj ⊗ central i) ≅ normal C.ideal := by
  let D := T.overLine M
  have hp : IsIso ((pullback (inside i M C)).map D.p) :=
    iso_base D (scalar ε) (T.parameter_line M) (pullback (inside i M C))
      (scalar_zero ε (inside i M C) (parameter_zero i T M C))
  exact (asIso ((pullback (inside i M C)).map D.p)).symm ≪≫
    ((pullbackComp C.ideal.subschemeι i).app M.obj).symm ≪≫ C.iso

theorem coefficientIso_hom :
    (pullback (inside i M C)).map (T.overLine M).p ≫ (coefficientIso i T M C).hom =
      (pullbackComp C.ideal.subschemeι i).inv.app M.obj ≫ C.iso.hom := by
  have hp : IsIso ((pullback (inside i M C)).map (T.overLine M).p) :=
    iso_base (T.overLine M) (scalar ε) (T.parameter_line M) (pullback (inside i M C))
      (scalar_zero ε (inside i M C) (parameter_zero i T M C))
  exact (asIso ((pullback (inside i M C)).map (T.overLine M).p)).hom_inv_id_assoc
    ((pullbackComp C.ideal.subschemeι i).inv.app M.obj ≫ C.iso.hom)

def restrictedObstruction : C.group :=
  reduced (T.overLine M) (T.p ≫ imageArrow i M C) (inside i M C)
    (conormalBundle C.cartier) (coefficientIso i T M C).hom

abbrev fromAmbient (e : ((T.overLine M).along (imageArrow i M C)).E ≅
    siteTensor M.obj (inside i M C).ker.sheaf) :=
  ambient_conormal _ (T.overLine M) (imageArrow i M C) (inside i M C)
    (conormalBundle C.cartier) (coefficientIso i T M C) e
    (T.parameter_line M) (parameter_zero i T M C)

theorem embedded [IsClosedImmersion i] [IsIntegral Y] (hp : T.p = quotient i) :
    ∃ (e : ((T.overLine M).along (imageArrow i M C)).E ≅ siteTensor M.obj (inside i M C).ker.sheaf)
      (a : unitLine C.ideal.subscheme ⟶ actualConormal i M C)
      (b : actualConormal i M C ⟶ conormal C.ideal)
      (z : a ≫ b = 0) (s : (ShortComplex.mk a b z).ShortExact),
      e.hom ≫ nativeIdealLineMultiplication (inside i M C).ker M.obj =
        Limits.pullback.fst (T.overLine M).p (imageArrow i M C) ∧
      Compared T (inside i M C) (T.overLine M) (imageArrow i M C) (conormalBundle C.cartier)
        (coefficientIso i T M C) (fromAmbient i T M C e) a b ∧
      restrictedObstruction i T M C = extensionClass C.cartier ⟨_,a,b,z,s⟩ := by
  obtain ⟨w,h⟩ := C.equation
  obtain ⟨q,hq,z,s⟩ := central_equation i C.ideal.subschemeι T hp M (sectionArrow i M C) w h
  exact first_order_conormal T (inside i M C) (T.overLine M) (imageArrow i M C)
    (conormalBundle C.cartier) (coefficientIso i T M C) (T.parameter_line M)
    (parameter_zero i T M C) (frames_line M) q hq z s

end
end EPI.ActualNormalConnecting.Realized
