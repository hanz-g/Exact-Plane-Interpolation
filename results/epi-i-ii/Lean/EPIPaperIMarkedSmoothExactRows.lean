import EPIPaperIMarkedSmoothEndpoint

/-! Every velocity gives a single row with both endpoint diagrams. The prescribed extension classes use these rows. -/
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

structure OnVelocity (w : Motion K) : Prop where
  row : ∃ (a : unitLine C.ideal.subscheme ⟶ C.inFamily (d w).j)
    (b : C.inFamily (d w).j ⟶ conormal C.ideal) (z : a ≫ b = 0)
    (e : (ShortComplex.mk a b z).ShortExact),
    Endpoint C (d w).j (d w).T (P.N w) (P.onSlice w) (d w).hp a b ∧
    familyClass d P C w = C.cls ⟨_,a,b,z,e⟩ ∧
    ∀ R : C.rows, (∃! u, (show C.rows from ⟨_,a,b,z,e⟩).Fixed R u) ↔
      familyClass d P C w = C.cls R

theorem on_velocity [IsIntegral X] [∀ w, IsClosedImmersion (d w).j]
    (w : Motion K) : OnVelocity C d P w := by
  obtain ⟨a,b,z,r,j,h⟩ := anchored C (d w).j (d w).T (P.N w) (P.onSlice w) (d w).hp
  let S : C.rows := ⟨_,a,b,z,r⟩
  exact ⟨a,b,z,r,j,h,fun R =>
    (classify_rigid C.cartier C.rigid S R).trans (congrArg (· = C.cls R) h.symm).to_iff⟩

structure BothRows (v : Ten → K × K) (f s : Bin K) : Prop where
  control : GeometricControl C B d P Q v f s
  fastRow : ∀ w, OnVelocity C d P w
  slowRow : ∀ w, OnVelocity B d Q w
  joint : ∀ (R : C.rows) (T : B.rows), ∃ w,
    familyClass d P C w = C.cls R ∧ familyClass d Q B w = B.cls T

theorem both_rows [IsIntegral X] [∀ w, IsClosedImmersion (d w).j]
    (h : GeometricControl C B d P Q v f s) : BothRows C B d P Q v f s := by
  refine ⟨h,on_velocity C d P,on_velocity B d Q,?_⟩
  intro R T
  obtain ⟨w,_,_,p,q⟩ := h.extensions R T
  exact ⟨w,p,q⟩

end
end EPI.Incidence.Coble.MarkedSmooth
