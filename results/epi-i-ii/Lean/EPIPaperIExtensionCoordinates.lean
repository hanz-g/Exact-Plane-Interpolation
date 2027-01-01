import EPIConormalRepresentatives
import EPIPaperINormalDirections

/-! Independent prescription of actual extension classes, with any
fixed common coordinate. These are the representatives of the marked
obstructions. No identification with the conormal of a total space
is used here. -/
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

def Selects (v : Ten → K × K) (f s : Bin K)
    (x : LocalData K → C.group) (y : LocalData K → B.group) : Prop :=
  ∀ τ : Fin 4 ↪ Ten, ∃ (a : Slice K τ →ₗ[K] K)
    (D : Germ.Chart) (k : Ten × Fin 2) (S : Columns K)
    (g : C.group → Coker v fast) (l : B.group → Coker v slow),
    D.four = τ ∧ Adapted v f s D k S ∧
    (∀ z, g (x z) = obstruction v fast z) ∧
    (∀ z, l (y z) = obstruction v slow z) ∧
    ∀ (R : C.rows) (T : B.rows),
      (∀ c : K, ∃! z : Slice K τ, a z = c ∧
        C.Identifies (x (velocityData f z.val)) R ∧
        B.Identifies (y (velocityData s z.val)) T) ∧
      ∀ (q p : ℕ) (hq : 0 < q) (hp : 0 < p),
        ∃! W, ContactOrders v f s D k S q p (g (C.cls R)) (l (B.cls T)) W ∧
          SpecializesAll v (Germ.marksOf W) ∧ LinkedAll v f s W hq hp

variable {v : Ten → K × K} {f s : Bin K}

theorem select_extensions :
    let _ := overClosed K C.ideal
    let _ := overClosed K B.ideal
    ∀ (x : LocalData K →ₗ[K] C.group) (y : LocalData K →ₗ[K] B.group),
    Directions v f s x y → Selects C B v f s x y := by
  let _ := overClosed K C.ideal
  let _ := overClosed K B.ideal
  dsimp only
  intro x y h
  obtain ⟨g,l,hg,hl,_,t⟩ := h
  intro τ
  obtain ⟨⟨e,he⟩,D,k,S,r,d,w⟩ := t τ
  let a := (LinearMap.fst K K (C.group × B.group)).comp e.toLinearMap
  refine ⟨a,D,k,S,g,l,r,d,hg,hl,fun R T =>
    ⟨fun c => ?_,fun q p hq hp => w q p hq hp (C.cls R) (B.cls T)⟩⟩
  have test (z : Slice K τ) :
      (a z = c ∧ C.Identifies (x (velocityData f z.val)) R ∧
        B.Identifies (y (velocityData s z.val)) T) ↔ e z = (c,C.cls R,B.cls T) := by
    rw [C.identifies_iff,B.identifies_iff,Prod.ext_iff,he]
    exact and_congr Iff.rfl ⟨fun u => Prod.ext u.1 u.2,fun u => ⟨congrArg Prod.fst u,congrArg Prod.snd u⟩⟩
  exact ⟨e.symm _,(test _).mpr (e.apply_symm_apply _),fun z hz =>
    e.injective (((test z).mp hz).trans (e.apply_symm_apply _).symm)⟩

end
end EPI.Incidence.Coble.SmoothingWithArcs
