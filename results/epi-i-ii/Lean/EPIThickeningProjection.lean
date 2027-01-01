import EPIThickeningTensor
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-! For a line bundle the projection formula identifies the coefficient
quotient with the restriction to the central fibre. The composite arrow
is the adjunction unit itself. -/
namespace EPI.ExtRow.Thickening
open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open BiranII.NativeClosedLineDiagram
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X Y : Scheme.{u}} (i : Y ⟶ X) (M : InvertibleSheaf X)

abbrev central := (pushforward i).obj (line Y)
abbrev quotient : line X ⟶ central i := Functor.LaxMonoidal.ε (pushforward i)

def projection : M.obj ⊗ central i ≅ nativePushPullLine i M.obj := by
  have h : IsIso (i.tensorPushforwardHom M.obj (line Y)) :=
    i.isIso_tensorPushforwardHom ((InvertibleSheaf.toFiniteLocallyFree X).obj M) (line Y)
  exact asIso (i.tensorPushforwardHom M.obj (line Y)) ≪≫
    (pushforward i).mapIso (ρ_ ((pullback i).obj M.obj))

theorem unit_help {N : Y.Modules} {B : X.Modules} (f : B ⟶ (pushforward i).obj N) :
    (ρ_ B).inv ≫ B ◁ Functor.LaxMonoidal.ε (pushforward i) ≫
      (f ▷ (pushforward i).obj (𝟙_ Y.Modules) ≫
        Functor.LaxMonoidal.μ (pushforward i) N (𝟙_ Y.Modules)) ≫
        (pushforward i).map (ρ_ N).hom = f := by
  rw [Category.assoc,whisker_exchange_assoc,← Functor.LaxMonoidal.right_unitality,← Category.assoc,
    ← rightUnitor_inv_naturality,Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem unit_factor :
    (ρ_ M.obj).inv ≫ M.obj ◁ quotient i ≫ (projection i M).hom =
      nativePushPullLineUnit i M.obj := by
  change (ρ_ M.obj).inv ≫ M.obj ◁ Functor.LaxMonoidal.ε (pushforward i) ≫
    i.tensorPushforwardHom M.obj (𝟙_ Y.Modules) ≫
      (pushforward i).map (ρ_ ((pullback i).obj M.obj)).hom = _
  exact unit_help i (nativePushPullLineUnit i M.obj)

variable {ε : Γ(X, ⊤)} (T : Thickening ε (central i)) (p : T.p = quotient i)

include p in
theorem line_reduction :
    (T.overLine M).p ≫ (projection i M).hom = nativePushPullLineUnit i M.obj := by
  change ((ρ_ M.obj).inv ≫ M.obj ◁ T.p) ≫ _ = _
  rw [Category.assoc,p,unit_factor]

end
end EPI.ExtRow.Thickening
