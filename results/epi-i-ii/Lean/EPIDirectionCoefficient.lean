import EPITransportEquation
import EPIDirectionZero

/-! The coefficient isomorphism of the conormal comparison obtained
by restricting the given model of the line on the special fibre. -/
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

theorem restrictLine_iso (hp : T.p = quotient j) : IsIso (restrictLine j N) := by
  let D := T.overLine N
  have h : IsIso ((pullback j).map D.p) :=
    iso_base D (scalar ε) (T.parameter_line N) (pullback j)
      (scalar_zero ε j (central_zero j T))
  have a : (pullback j).map D.p ≫ restrictLine j N = 𝟙 _ := by
    change (pullback j).map (T.overLine N).p ≫ _ = _
    rw [over_reduce j N T hp]
    exact restrict_reduce j N
  refine ⟨(pullback j).map D.p,?_,a⟩
  apply (cancel_epi ((pullback j).map D.p)).mp
  erw [← Category.assoc,a,Category.id_comp]

def fromDirection (hp : T.p = quotient j) :
    (pullback (C.ideal.subschemeι ≫ j)).obj (reducedLine j N) ≅ normal C.ideal := by
  have h := restrictLine_iso j T N hp
  exact (pullbackComp C.ideal.subschemeι j).symm.app (reducedLine j N) ≪≫
    (pullback C.ideal.subschemeι).mapIso (asIso (restrictLine j N) ≪≫ e.symm) ≪≫ C.iso

theorem fromDirection_hom (hp : T.p = quotient j) :
    (C.fromDirection j T N e hp).hom =
      (pullbackComp C.ideal.subschemeι j).inv.app (reducedLine j N) ≫
      (pullback C.ideal.subschemeι).map (restrictLine j N ≫ e.inv) ≫ C.iso.hom := rfl

end
end EPI.ActualNormalConnecting.Realized
