import EPIPaperICommonLiftRescale

/-! Simultaneous rescaling preserves the diagonal and the off-diagonal entries on every overlap. -/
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

variable {C j N e d a}
variable (P Q : Neighborhood C j N d) {W : Y.Opens} (f : W ⟶ P.ambient) (l : W ⟶ Q.ambient)


theorem scaled_restrict {U : Y.Opens} {F : Y.Modules} (m : LineFrame F U) (i : W ⟶ U) :
    ((scaledFrame a m).restrict i).section₀ =
      (resUnit a W).val • (m.restrict i).section₀ :=
  restrict_times (F:=F) a m.section₀ i

theorem Neighborhood.same_frame (c : Γ(Y,W))
    (h : (Q.frame.restrict l).section₀ = c • (P.frame.restrict f).section₀) :
    ((Q.scale ha).frame.restrict l).section₀ =
      c • ((P.scale ha).frame.restrict f).section₀ := by
  change ((scaledFrame a Q.frame).restrict l).section₀ =
    c • ((scaledFrame a P.frame).restrict f).section₀
  rw [scaled_restrict,scaled_restrict,h,smul_comm]

theorem Neighborhood.same_change (z : Γ(Y,W))
    (k : N.obj.presheaf.map f.op P.equation = N.obj.presheaf.map l.op Q.equation +
      Y.presheaf.map W.leTop.op ε • z • (P.frame.restrict f).section₀) :
    N.obj.presheaf.map f.op (P.scale ha).equation =
      N.obj.presheaf.map l.op (Q.scale ha).equation +
      Y.presheaf.map W.leTop.op ε • z • ((P.scale ha).frame.restrict f).section₀ := by
  let r : Γ(Y,W) := Y.presheaf.map W.leTop.op ε
  change N.obj.presheaf.map f.op (times (F:=N.obj) (U:=P.ambient) a P.equation) =
    N.obj.presheaf.map l.op (times (F:=N.obj) (U:=Q.ambient) a Q.equation) +
      r • z • ((scaledFrame a P.frame).restrict f).section₀
  rw [restrict_times,restrict_times,scaled_restrict,k,smul_add]
  apply congrArg ((resUnit a W).val • N.obj.presheaf.map l.op Q.equation + ·)
  exact (smul_comm (resUnit a W).val r (z • (P.frame.restrict f).section₀)).trans
    (congrArg (r • ·) (smul_comm (resUnit a W).val z _))

end
end EPI.Incidence.Coble.TwoWeights.Lift
