import EPIPaperIThickeningTests
import EPIPlaneSymbolIncidence

/-! Compare the actual restriction image with the full incidence kernel, keeping the chosen disk fixed. -/
namespace EPI.Incidence.Coble.TwoWeights.Disk
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open AlgebraicGeometry.Scheme.Modules
open ProjectiveMarks BlowCenter BlowBase Hartogs
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open BiranII Module IntegralSpecialization
open Bridge Seam Smoothing MarkedSlice PowerSeries
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
attribute [local instance] Hartogs.over
variable {K : Type u} [Field K] {b : Ten → PowerSeries K × PowerSeries K}
variable (e : Function.Injective (centres b)) {D T A B : Div} {x y : coeffRing K} {q p a c w : ℕ}

open CentralJets Cusp Germ
variable {v : Ten → K × K}

theorem system_limit [Infinite K] (U : MarkedCharts v b A x q) (V : MarkedCharts v b B y p)
    (d : 0 ≤ D.1) (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (t : D - (a • A + c • B) = T) (wf : q*a ≤ w) (ws : p*c ≤ w) :
    finrank K (imageAt e D w) ≤ finrank K (LinearMap.ker (system U V D T a c)) := by
  have k : w - 1 + 1 = w := Nat.sub_add_cancel ((Nat.mul_pos hq ha).trans_le wf)
  rw [image_rank,system_dimension U V D T ha hc]
  have g := (cut_defect U V d cop hq hp ha hc t (w:=w-1)
    (by rwa [k]) (by rwa [k])).2
  rwa [increment_eq,k] at g

theorem truncated_rows {u : CoeffCol A → PowerSeries K} (hq : 0 < q)
    (h : truncated A b (q-1) (Seam.unpack u)) :
    ∀ i, (PowerSeries.X : PowerSeries K)^q ∣ jetRows A b u i := by
  obtain ⟨z,t,s⟩ := h
  have g := congrArg (Seam.pack (A.1.toNat+1)) t
  rw [Seam.pack_unpack,Seam.pack_unpack] at g
  rwa [g,Nat.sub_add_cancel hq] at s

end
end EPI.Incidence.Coble.TwoWeights.Disk
