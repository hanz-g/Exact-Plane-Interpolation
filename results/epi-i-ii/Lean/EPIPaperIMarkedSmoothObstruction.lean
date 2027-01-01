import EPIPaperIMarkedSmoothExtension

/-! The same boundary maps both detect section liftability and classify all independent conormal extensions on the two curves. -/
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
variable {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))] {M N : X.Modules}
variable (C : Realized K M) (B : Realized K N) {Y : Scheme.{u}} {i : X ⟶ Y}
  (d : Motion K → Direction i) (P : LiftedLine d M) (Q : LiftedLine d N)

theorem obstruction [PerfectField K] [∀ w, IsClosedImmersion (d w).j]
    (a : Charts v f s) (m : Function.Surjective (jointMap v f s))
    (q : Joint C B v f s d P Q) : GeometricControl C B d P Q v f s := by
  let _ := overClosed K C.ideal
  let _ := overClosed K B.ideal
  obtain ⟨j,l,e,⟨w,z,_⟩,_⟩ := q
  have u := realizes a m e.1 e.2 w z
  refine ⟨u,j,l,?_,fun b => (u.2.2.1 b).trans (family_zero d P C b),
    fun b => (u.2.2.2.1 b).trans (family_zero d Q B b)⟩
  intro R T
  obtain ⟨b,t,r⟩ := u.2.1 (C.cls R) (B.cls T)
  exact ⟨b,in_direction C d P j b R t,in_direction B d Q l b T r,t,r⟩

end
end EPI.Incidence.Coble.MarkedSmooth
