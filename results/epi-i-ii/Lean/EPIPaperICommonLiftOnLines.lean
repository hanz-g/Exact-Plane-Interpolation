import EPIPaperICommonLiftKept

/-! Read a simultaneous velocity on the actual marked bundle with the canonical comparison. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
open TangentBase
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open Transverse EPI.Incidence.Coble.Normal MarkedSlice Hartogs ProjectiveMarks
open PlaneBase BlowBase BlowCenter
open EPI.ExtRow EPI.ExtRow.Thickening
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {K : Type u} [Field K] {v : Ten → K × K}

variable {R : Type u} [CommRing R]
variable {F : TangentBase.Family v R} {A : Reduction F.b F.σ v} (P : ∀ w, TangentBase.Slice F A w)

open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
attribute [local instance] Hartogs.over


open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)


theorem on_identified {X Y : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))] {M : X.Modules}
    (C : Realized K M) (j : X ⟶ Y) {ε : Γ(Y,⊤)} (T : Thickening ε (Thickening.central j))
    {N N' : InvertibleSheaf Y} (h : N = N') (e : M ≅ (pullback j).obj N.obj) :
    ∃ e' : M ≅ (pullback j).obj N'.obj, C.velocityClass j T N' e' = C.velocityClass j T N e := by
  subst N'
  exact ⟨e,rfl⟩

theorem at_velocity {a : Div} (C : Realized K (strict v a)) (w : Motion K)
    (L : LiftedLine (fun w => (P w).model.direction) (strict v a))
    (h : L.N w = markedLine (separate_motion F.distinct w) a) :
    ∃ e : strict v a ≅ (pullback (P w).model.j).obj (strict (movingSites v w) a),
      C.velocityClass (P w).model.j (P w).model.T
        (markedLine (separate_motion F.distinct w) a) e =
        familyClass (fun w => (P w).model.direction) L C w :=
  on_identified (M:=strict v a) (N:=L.N w) (N':=markedLine (separate_motion F.distinct w) a) C (P w).model.j (P w).model.T h (L.onSlice w)

end
end EPI.Incidence.Coble.TwoWeights.Lift
