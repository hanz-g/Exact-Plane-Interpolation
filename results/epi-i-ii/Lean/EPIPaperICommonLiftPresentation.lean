import EPIPaperICommonLiftMovingUnits

/-! Once the class is fixed, unnormalized local lifts and frame formulas suffice everywhere. -/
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


structure Presentation where
  row : C.rows
  class_eq : C.cls row = C.velocityClass j T N e
  square : Comparison C j T N e hp row
  unit : Γ(Y,⊤)ˣ
  matches_eq : e.hom.app ⊤ C.section₀ = j.appTop unit.val • d.hom.app ⊤ C.section₀

theorem present [IsClosedImmersion j] [IsIntegral X]
    (hn : ∃ a : Γ(Y,⊤)ˣ,
      e.hom.app ⊤ C.section₀ = j.appTop a.val • d.hom.app ⊤ C.section₀) :
    Nonempty (Presentation C j T N e hp d) := by
  obtain ⟨R,z,⟨Q⟩⟩ := from_divisor C j T N e hp
  obtain ⟨a,f⟩ := hn
  exact ⟨⟨R,z,Q,a,f⟩⟩

variable {C j T N e hp d}
  (S : Presentation C j T N e hp d)
  (A : Neighborhood C j N d)
  {H : C.ideal.subscheme.Modules}

def Presentation.chart (w : LineFrame H A.region) : BinaryFrame.Chart S.row.i S.row.p H :=
  ((A.scale S.matches_eq).data T hp).chart (T.parameter_line N)
    (zero_on_divisor C j T) S.square w

end
end EPI.Incidence.Coble.TwoWeights.Lift
