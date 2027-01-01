import EPIPaperIMarkedSmoothNormal
import EPIPaperISectionCurveGeometric

/-! Realization with the actual conormal of the strict curve in the moving surface, with fixed endpoints. -/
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

structure InDirection (w : Motion K) (R : C.rows) : Prop where
  exactRow : ∃ (a : unitLine C.ideal.subscheme ⟶ C.inFamily (d w).j)
    (b : C.inFamily (d w).j ⟶ conormal C.ideal) (z : a ≫ b = 0)
    (e : (ShortComplex.mk a b z).ShortExact),
    ∃! u, (show C.rows from ⟨_,a,b,z,e⟩).Fixed R u

theorem in_direction (r : ActualRows C d P) (w : Motion K)
    (R : C.rows) (u : familyClass d P C w = C.cls R) : InDirection C d w R := by
  obtain ⟨a,b,z,t,_,m,_⟩ := r w
  exact ⟨⟨a,b,z,t,(m R).mpr u⟩⟩

structure GeometricControl (v : Ten → K × K) (f s : Bin K) : Prop where
  maps : let _ := overClosed K C.ideal
    let _ := overClosed K B.ideal
    Realizes v f s (familyClass d P C) (familyClass d Q B)
  swift : ActualRows C d P
  gentle : ActualRows B d Q
  extensions : ∀ R T, ∃ w, InDirection C d w R ∧ InDirection B d w T ∧
    familyClass d P C w = C.cls R ∧ familyClass d Q B w = B.cls T
  lifts_fast : ∀ w, Tangent v (locus K fast) w ↔ extendsIn d P C w
  lifts_slow : ∀ w, Tangent v (locus K slow) w ↔ extendsIn d Q B w

end
end EPI.Incidence.Coble.MarkedSmooth
