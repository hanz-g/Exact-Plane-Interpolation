import EPIPaperICommonLiftPresentation

/-! All transition coefficients are read before the common change of normalization. -/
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

variable {C j T N e hp d}
  (S : Presentation C j T N e hp d)
  (A : Neighborhood C j N d)
  {H : C.ideal.subscheme.Modules}
  (w : LineFrame H A.region)
  (B : Neighborhood C j N d) (v : LineFrame H B.region)
  {P : C.ideal.subscheme.Opens} {W : Y.Opens}


def Presentation.transition (i : P ⟶ A.region) (k : P ⟶ B.region)
    (f : W ⟶ A.ambient) (l : W ⟶ B.ambient) (a : P ≤ (C.through j) ⁻¹ᵁ W)
    (h : IsAffineOpen P) (t : Nonempty P) (c z : Γ(Y,W)) (b : Γ(C.ideal.subscheme,P))
    (r : (B.frame.restrict l).section₀ = c • (A.frame.restrict f).section₀)
    (o : N.obj.presheaf.map f.op A.equation = N.obj.presheaf.map l.op B.equation +
      Y.presheaf.map W.leTop.op ε • z • (A.frame.restrict f).section₀)
    (u : (v.restrict k).section₀ = b • (w.restrict i).section₀) :
    Transition (M:=conormalBundle C.cartier) (S.chart A w) (S.chart B v) P :=
  ((A.scale S.matches_eq).data T hp).transition (T.parameter_line N) (zero_on_divisor C j T)
    S.square w ((B.scale S.matches_eq).data T hp) v i k f l a h t c z b
    (Neighborhood.same_frame S.matches_eq A B f l c r)
    (Neighborhood.same_change S.matches_eq A B f l z o) u

end
end EPI.Incidence.Coble.TwoWeights.Lift
