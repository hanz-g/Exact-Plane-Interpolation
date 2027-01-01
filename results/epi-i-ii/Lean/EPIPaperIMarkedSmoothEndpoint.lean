import EPIPaperIMarkedSmoothProposition

/-! Retain both endpoint comparisons with the ambient ideal in the conormal sequence of a marked velocity. -/
namespace EPI.Incidence.Coble.MarkedSmooth
noncomputable section
set_option autoImplicit false
open IsLocalRing MarkedSlice
open scoped KaehlerDifferential

open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Transverse EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.SmoothingWithArcs EPI.Incidence.Coble.Bridge
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open EPI.ExtRow EPI.ExtRow.Thickening
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPI.PolynomialJet
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}

open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection BiranII.NativeIdealLineMultiplication
open EPI.ActualNormalConnecting.LineExtension
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
variable {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))] {M : X.Modules}
variable (C : Realized K M) {Y : Scheme.{u}} (j : X ⟶ Y) {ε : Γ(Y,⊤)}
  (T : Thickening ε (central j)) (N : InvertibleSheaf Y) (e : M ≅ (pullback j).obj N.obj)
  (hp : T.p = quotient j)

structure Endpoint (a : unitLine C.ideal.subscheme ⟶ C.inFamily j)
    (b : C.inFamily j ⟶ conormal C.ideal) : Prop where
  axes : ∃ (v : ((T.overLine N).along (C.sourceArrow j N e)).E ≅
        siteTensor N.obj (C.through j).ker.sheaf) (hε : (C.through j).appTop ε = 0),
    v.hom ≫ nativeIdealLineMultiplication (C.through j).ker N.obj =
      Limits.pullback.fst (T.overLine N).p (C.sourceArrow j N e) ∧
    Compared T (C.through j) (T.overLine N) (C.sourceArrow j N e) (conormalBundle C.cartier)
      (C.fromDirection j T N e hp) (ambient_conormal _ (T.overLine N)
        (C.sourceArrow j N e) (C.through j) (conormalBundle C.cartier)
        (C.fromDirection j T N e hp) v (T.parameter_line N) hε) a b

theorem anchored [IsClosedImmersion j] [IsIntegral X] (hp : T.p = quotient j) :
    ∃ (a : unitLine C.ideal.subscheme ⟶ C.inFamily j)
      (b : C.inFamily j ⟶ conormal C.ideal) (z : a ≫ b = 0)
      (s : (ShortComplex.mk a b z).ShortExact),
      Endpoint C j T N e hp a b ∧ C.velocityClass j T N e = C.cls ⟨_,a,b,z,s⟩ := by
  obtain ⟨w,hw⟩ := C.model_equation e
  obtain ⟨q,hq,z,s⟩ := central_equation j C.ideal.subschemeι T hp N (C.equationArrow ≫ e.hom) w hw
  have hε : (C.through j).appTop ε = 0 := by
    rw [Realized.through,Scheme.Hom.comp_appTop,ConcreteCategory.comp_apply,central_zero j T,map_zero]
  obtain ⟨v,a,b,h,r,k,m,hc⟩ := first_order_conormal T (C.through j) (T.overLine N)
    (C.sourceArrow j N e) (conormalBundle C.cartier) (C.fromDirection j T N e hp)
    (T.parameter_line N) hε (frames_line N) q hq z s
  exact ⟨a,b,h,r,⟨v,hε,k,m⟩,(C.velocity_read j T N e hp).trans hc⟩

end
end EPI.Incidence.Coble.MarkedSmooth
