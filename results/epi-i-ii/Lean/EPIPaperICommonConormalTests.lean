import EPIPaperICommonArcSurface

/-! After choosing the two actual short exact sequences, prescribe their leading normal classes on one disk. The same central representatives test every power and every degree. -/
namespace EPI.Incidence.Coble.SmoothingWithArcs
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
universe u
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.SmoothFiber EPI.Incidence.Coble.NormalBase
open EPI.Incidence.Coble.ParameterOpen EPI.Incidence.Coble.CommonOpen
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Crossing EPI.Incidence.Coble.CenterMeet
open EPI.Incidence.Coble.CurveField EPI.Incidence.Coble.MarkedSlice
open EPI.Incidence.Coble.IntegralSpecialization EPI.Incidence.Coble.Cusp
open EPIShared.ActualAtSitesMatrix BiranII Module
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K]

open TwoWeights ShortContact

open CentralJets EPI.Directional

open EPI.ActualNormalConnecting Transverse

open AlgebraicGeometry.Scheme.Modules
open EPI.PolynomialJet
open BiranII.NativeStandardProjectivePlaneIntegral

variable {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))] {M N : X.Modules}
variable (C : Realized K M) (B : Realized K N)


open EPI.ExtRow EPI.ExtRow.Thickening EPI.ActualNormalConnecting.Realized
variable {v : Ten → K × K} {f s : Bin K}


open ArcDifference
variable {Y : Scheme.{u}} {i : X ⟶ Y}
  (d : Motion K → Direction i) (P : LiftedLine d M) (Q : LiftedLine d N)


open EPI.Incidence.Coble.MarkedSmooth (BothRows OnVelocity Endpoint)
variable (m : Function.Injective v) (A : Actual v fast f) (G : Actual v slow s)

def ConormalTests (g : C.group → Coker v fast) (l : B.group → Coker v slow)
    (m : Function.Injective v) (A : Actual v fast f) (G : Actual v slow s) : Prop :=
  ∀ τ : Fin 4 ↪ Ten, ∃ (a : Slice K τ →ₗ[K] K) (H : Germ.Chart) (k : Ten × Fin 2) (S : Columns K),
    H.four = τ ∧ Adapted v f s H k S ∧
    ∀ (R : C.rows) (T : B.rows) (q p : ℕ) (hq : 0 < q) (hp : 0 < p),
      ∃! W, Disk.TestedArc m A G H k S hq hp (g (C.cls R)) (l (B.cls T)) W ∧
        (∀ w, fastTest W q w ↔ familyClass d P C w = C.cls R) ∧
        (∀ w, slowTest W p w ↔ familyClass d Q B w = B.cls T) ∧
        ∀ c : K, ∃! z : Slice K τ, a z = c ∧ fastTest W q z.val ∧ slowTest W p z.val

theorem conormal_tests [Infinite K] (pr : Prime f) (sep : ¬ f ∣ s)
    (h : Joint C B v f s d P Q) :
    let _ := overClosed K C.ideal
    let _ := overClosed K B.ideal
    ∃ (g : C.group ≃ₗ[K] Coker v fast) (l : B.group ≃ₗ[K] Coker v slow),
      (∀ w, g (familyClass d P C w) = differential v fast f w) ∧
      (∀ w, l (familyClass d Q B w) = differential v slow s w) ∧
      ConormalTests C B d P Q g l m A G := by
  let _ := overClosed K C.ideal
  let _ := overClosed K B.ideal
  obtain ⟨_,_,e,⟨gx,ly,sel⟩,_⟩ := h
  refine ⟨e.1,e.2,gx,ly,fun τ => ?_⟩
  obtain ⟨a,D,k,S,four,u,r⟩ := sel τ
  refine ⟨a,D,k,S,four,u,fun R T q p hq hp => ?_⟩
  obtain ⟨z,t⟩ := r R T
  obtain ⟨W,⟨o,b,w⟩,l⟩ := t q p hq hp
  have x (v' : Motion K) : fastTest W q v' ↔ familyClass d P C v' = C.cls R := by
    rw [(detect u o hq hp v').1,← gx,e.1.injective.eq_iff]
  have y (v' : Motion K) : slowTest W p v' ↔ familyClass d Q B v' = B.cls T := by
    rw [(detect u o hq hp v').2,← ly,e.2.injective.eq_iff]
  refine ⟨W,⟨Disk.tested_arc m A G pr sep o b w,x,y,?_⟩,
    fun W' j => l W' ⟨j.1.contacts,j.1.specializes,j.1.linked⟩⟩
  simp only [x,y]
  exact z

end
end EPI.Incidence.Coble.SmoothingWithArcs
