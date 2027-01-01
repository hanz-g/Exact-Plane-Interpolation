import EPI.SeamNodeLocalThickness
import EPI.SeamLocalDiskResult
import EPI.NormalArcSeries

/-! Detect the singular points of the special fibre by the failure of lifting along the actual first-order base parameter. -/
namespace EPI.Incidence.Coble.SpecialNode
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Image Bridge EPI.Leading
variable {K : Type*} [Field K] {m : ℕ} {z : Fin 2 → K} {S : Expansion K m}

theorem two_reduce (K : Type*) [Field K] :
    (red K).comp (twoDigits K) = PowerSeries.constantCoeff := by
  ext f
  rfl

theorem two_moving (K : Type*) [Field K] : twoDigits K PowerSeries.X ≠ 0 := by
  intro e
  have g := congrArg (fun a : Incidence.D K => a.snd) e
  change PowerSeries.coeff 1 (PowerSeries.X : PowerSeries K) = 0 at g
  simp at g

def Blocked (S : Expansion K m) (z : Fin 2 → K) :=
  eval z (residualRows S 0) = 0 ∧ ¬ Nonempty (OldDisk (twoDigits K) (red K) S z)

theorem node_blocked (h : AtContact PowerSeries.constantCoeff z S.base S.layer) :
    Blocked S z := by
  refine ⟨h.on_lead,fun p => two_moving K ?_⟩
  exact (thickness_one h (twoDigits K) (two_reduce K)).mp p

theorem blocked_iff (b : regular S z) :
    Blocked S z ↔ AtContact PowerSeries.constantCoeff z S.base S.layer := by
  refine ⟨?_,node_blocked⟩
  rintro ⟨l,o⟩
  apply b.contact _ l
  by_contra h
  obtain ⟨i,g⟩ := b.outside (A:=Incidence.D K) h l
  obtain ⟨x,_⟩ := (g (dual_thick K) (two_reduce K)).2 ⟨liftK K (z i),rfl⟩
  exact o ⟨x⟩

theorem bridge_lifts (b : regular S z) (h : eval z (residualBase S) = 0) {t : K}
    (g : atPair t 1 (fiberAt z (residualRows S)) = 0) :
    Nonempty (FiniteDisk (twoDigits K) (red K) S z t) := by
  obtain ⟨i,l⟩ := b.at_finite (A:=Incidence.D K) h
  obtain ⟨x,_⟩ := (l t g (dual_thick K) (two_reduce K)).2 ⟨liftK K (z i),rfl⟩
  exact ⟨x⟩

end
end EPI.Incidence.Coble.SpecialNode
