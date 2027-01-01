import EPIPaperIExtensionCoordinates
import EPIDirectionCoordinates

/-! Simultaneously prescribing two actual obstruction maps.
Only their coordinates on velocities need to be compared. -/
namespace EPI.Incidence.Coble.SmoothingWithArcs
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
universe u w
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


def Prescribes (v : Ten → K × K) (f s : Bin K)
    (x : Motion K → C.group) (y : Motion K → B.group)
    (g : C.group → Coker v fast) (l : B.group → Coker v slow) : Prop :=
  ∀ τ : Fin 4 ↪ Ten, ∃ (a : Slice K τ →ₗ[K] K)
    (D : Germ.Chart) (k : Ten × Fin 2) (S : Columns K),
    D.four = τ ∧ Adapted v f s D k S ∧
    ∀ (R : C.rows) (T : B.rows),
      (∀ c : K, ∃! z : Slice K τ, a z = c ∧ x z.val = C.cls R ∧ y z.val = B.cls T) ∧
      ∀ (q p : ℕ) (hq : 0 < q) (hp : 0 < p),
        ∃! W, ContactOrders v f s D k S q p (g (C.cls R)) (l (B.cls T)) W ∧
          SpecializesAll v (Germ.marksOf W) ∧ LinkedAll v f s W hq hp

variable {v : Ten → K × K} {f s : Bin K}

theorem frame_selects_velocity (a : Motion K → C.group) (b : Motion K → B.group) :
    let _ := overClosed K C.ideal
    let _ := overClosed K B.ideal
    ∀ (x : LocalData K →ₗ[K] C.group) (y : LocalData K →ₗ[K] B.group),
    Directions v f s x y →
    ∀ (g : C.group ≃ₗ[K] Coker v fast) (l : B.group ≃ₗ[K] Coker v slow),
    (∀ w, g (a w) = differential v fast f w) →
    (∀ w, l (b w) = differential v slow s w) →
    Prescribes C B v f s a b g l := by
  let _ := overClosed K C.ideal
  let _ := overClosed K B.ideal
  dsimp only
  rintro x y ⟨g₀,l₀,gx,ly,_,t⟩ g l ga lb τ
  obtain ⟨⟨e,he⟩,D,k,S,r,h,w⟩ := t τ
  let u := (LinearMap.fst K K (C.group × B.group)).comp e.toLinearMap
  refine ⟨u,D,k,S,r,h,fun R T => ?_⟩
  let F := g₀.symm (g (C.cls R))
  let G := l₀.symm (l (B.cls T))
  refine ⟨fun c => ?_,fun q p hq hp => ?_⟩
  · have test (z : Slice K τ) :
        (u z = c ∧ a z.val = C.cls R ∧ b z.val = B.cls T) ↔ e z = (c,F,G) := by
      rw [Prod.ext_iff,he,Prod.ext_iff]
      change _ ↔ u z = c ∧ x (velocityData f z.val) = F ∧ y (velocityData s z.val) = G
      rw [← g₀.injective.eq_iff (a := x _),← l₀.injective.eq_iff (a := y _),gx,ly]
      unfold F G
      rw [g₀.apply_symm_apply,l₀.apply_symm_apply,← g.injective.eq_iff (a := a _),
        ← l.injective.eq_iff (a := b _),ga,lb]
      rfl
    exact ⟨e.symm _,(test _).mpr (e.apply_symm_apply _),fun z hz =>
      e.injective (((test z).mp hz).trans (e.apply_symm_apply _).symm)⟩
  · have hW := w q p hq hp F G
    unfold F G at hW
    rw [g₀.apply_symm_apply,l₀.apply_symm_apply] at hW
    exact hW

end
end EPI.Incidence.Coble.SmoothingWithArcs
