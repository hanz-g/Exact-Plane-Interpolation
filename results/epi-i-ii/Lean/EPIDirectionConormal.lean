import EPIDirectionCoefficient
import EPICanonicalNormalRead

/-! The actual conormal sequence in the given direction,
on the original closed subscheme of the fixed fibre. -/
namespace EPI.ActualNormalConnecting.Realized
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ExtRow EPI.ExtRow.Thickening BiranII.NativeClosedLineDiagram
open LineExtension
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k] {Z : Scheme.{u}} [Z.Over (Spec (CommRingCat.of k))]
  {L : Z.Modules} (C : Realized k L)
  {Y : Scheme.{u}} (j : Z ⟶ Y) {ε : Γ(Y,⊤)} (T : Thickening ε (central j))
  (N : InvertibleSheaf Y) (e : L ≅ (pullback j).obj N.obj)

abbrev through := C.ideal.subschemeι ≫ j
abbrev sourceArrow := lift_equation j N (C.equationArrow ≫ e.hom)
abbrev inFamily := conormalAlong (C.through j).ker (C.through j)

def velocityClass : C.group :=
  C.readActual (directionClass j T N e C.equationArrow)

theorem velocity_read (hp : T.p = quotient j) :
    C.velocityClass j T N e =
      reduced (T.overLine N) (T.p ≫ C.sourceArrow j N e) (C.through j)
        (conormalBundle C.cartier) (C.fromDirection j T N e hp).hom := by
  unfold velocityClass
  rw [readActual_apply,fromDirection_hom]
  unfold reduced
  rw [hp]
  exact tower_map j C.ideal.subschemeι (restrictLine j N ≫ e.inv) C.iso.hom
    (cohomologyδ (T.overLine N).short 0 1 rfl (element (under j N (C.equationArrow ≫ e.hom))))

theorem velocity_zero [IsClosedImmersion j] (hp : T.p = quotient j) :
    C.velocityClass j T N e = 0 ↔ ∃ v : Γ(N.obj,⊤),
      j.pullbackSections N.obj ⊤ v =
        ((pullback j).obj N.obj).unitHomEquivTop (C.equationArrow ≫ e.hom) := by
  let _ := overClosed k C.ideal
  exact (map_eq_zero_iff C.readActual C.readActual.injective).trans
    (direction_zero j T hp N e C.equationArrow)

theorem velocity_row [IsClosedImmersion j] [IsIntegral Z] (hp : T.p = quotient j) :
    ∃ (a : unitLine C.ideal.subscheme ⟶ C.inFamily j)
      (b : C.inFamily j ⟶ conormal C.ideal) (z : a ≫ b = 0)
      (s : (ShortComplex.mk a b z).ShortExact),
      C.velocityClass j T N e = C.cls ⟨_,a,b,z,s⟩ := by
  obtain ⟨w,hw⟩ := C.model_equation e
  obtain ⟨q,hq,z,s⟩ := central_equation j C.ideal.subschemeι T hp N (C.equationArrow ≫ e.hom) w hw
  have hε : (C.through j).appTop ε = 0 := by
    rw [through,Scheme.Hom.comp_appTop,ConcreteCategory.comp_apply,central_zero j T,map_zero]
  obtain ⟨_,a,b,h,r,_,_,hc⟩ := first_order_conormal T (C.through j) (T.overLine N)
    (C.sourceArrow j N e) (conormalBundle C.cartier) (C.fromDirection j T N e hp)
    (T.parameter_line N) hε (frames_line N) q hq z s
  exact ⟨a,b,h,r,(C.velocity_read j T N e hp).trans hc⟩

end
end EPI.ActualNormalConnecting.Realized
