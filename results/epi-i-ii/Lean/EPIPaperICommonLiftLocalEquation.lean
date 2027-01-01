import EPIPaperICommonLiftReduction

/-! Data at a point of the strict curve. Only a lift of the given equation on the surface, in any ambient frame, is needed. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ExtRow EPI.ExtRow.Thickening BiranII.NativeClosedLineDiagram
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPI.ActualNormalConnecting.LineExtension
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {M : X.Modules} (C : Realized K M)
  {Y : Scheme.{u}} (j : X ⟶ Y) {ε : Γ(Y,⊤)}
  (T : Thickening ε (Thickening.central j)) (N : InvertibleSheaf Y) (e : M ≅ (pullback j).obj N.obj)
  (hp : T.p = Thickening.quotient j)



open BinaryFrame

theorem value_on (V : X.Opens) :
    (C.equationArrow ≫ e.hom).app V (1 : Γ(X,V)) =
      e.hom.app V (M.presheaf.map V.leTop.op C.section₀) := by
  exact congrArg (e.hom.app V)
    ((M.unitHomEquivTop_symm_val_app C.section₀ V (1 : Γ(X,V))).trans
      (one_smul Γ(X,V) _))

structure Neighborhood where
  ambient : Y.Opens
  region : C.ideal.subscheme.Opens
  affine : IsAffineOpen region
  inside : region ≤ (C.through j) ⁻¹ᵁ ambient
  frame : LineFrame N.obj ambient
  equation : Γ(N.obj,ambient)
  fiber : j.pullbackSections N.obj ambient equation =
    e.hom.app (j ⁻¹ᵁ ambient)
      (M.presheaf.map (j ⁻¹ᵁ ambient).leTop.op C.section₀)

variable {C j N e}
def Neighborhood.data (A : Neighborhood C j N e) :
    Local (T.overLine N) (C.sourceArrow j N e) (C.through j) T where
  ambient := A.ambient
  region := A.region
  affine := A.affine
  inside := A.inside
  frame := A.frame
  equation := A.equation
  reduces := reduces C j T N e hp A.equation (A.fiber.trans (value_on C j N e _).symm)

end
end EPI.Incidence.Coble.TwoWeights.Lift
