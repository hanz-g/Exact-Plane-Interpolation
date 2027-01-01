import EPIPaperICommonLiftEquationUnit

/-! Restricting a single global factor to different charts rescales all equations compatibly. -/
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
variable (d : M ≅ (pullback j).obj N.obj)
  (a : Γ(Y,⊤)ˣ)
  (ha : e.hom.app ⊤ C.section₀ = j.appTop a.val • d.hom.app ⊤ C.section₀)


abbrev resUnit {Z : Scheme.{u}} (a : Γ(Z,⊤)ˣ) (U : Z.Opens) : Γ(Z,U)ˣ :=
  Units.map (baseMap U.leTop).toMonoidHom a

theorem resUnit_map {Z : Scheme.{u}} (a : Γ(Z,⊤)ˣ) {U V : Z.Opens} (i : V ⟶ U) :
    baseMap i (resUnit a U).val = (resUnit a V).val := by
  have t : i ≫ U.leTop = V.leTop := Subsingleton.elim _ _
  exact ((ConcreteCategory.congr_hom (Z.presheaf.map_comp U.leTop.op i.op) a.val).symm.trans
    (congrArg (fun j : V ⟶ ⊤ => Z.presheaf.map j.op a.val) t))

theorem resUnit_fiber (V : Y.Opens) :
    j.app V (resUnit a V).val = baseMap (j ⁻¹ᵁ V).leTop (j.appTop a.val) :=
  ConcreteCategory.congr_hom (j.naturality V.leTop.op) a.val

include ha in
theorem local_scale (U : Y.Opens) :
    e.hom.app (j ⁻¹ᵁ U) (M.presheaf.map (j ⁻¹ᵁ U).leTop.op C.section₀) =
      j.app U (resUnit a U).val •
        d.hom.app (j ⁻¹ᵁ U) (M.presheaf.map (j ⁻¹ᵁ U).leTop.op C.section₀) := by
  let V := j ⁻¹ᵁ U
  let F := shrink ((pullback j).obj N.obj) V.leTop
  rw [Hom.naturality_apply,Hom.naturality_apply,resUnit_fiber]
  exact (congrArg F ha).trans (F.map_smulₛₗ _ _)

end
end EPI.Incidence.Coble.TwoWeights.Lift
