import EPIPaperILinkedMinimum
import EPIPaperICommonSlowFirst

/-! Reaching the expected dimension forces stabilization of every later image on that disk. -/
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

open CentralJets Cusp Germ MarkedCharts

attribute [local instance 2100] Field.toCommRing
variable {v : Ten → K × K} {W : Variables → PowerSeries K} {f s : Bin K}
  {r : TestRow fast → K} {l : TestRow slow → K}

open EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Incidence.Coble.Transverse EPI.Incidence.Coble.Normal
variable {H : Germ.Chart} {k : Ten × Fin 2} {J : Columns K}
variable {U : Coker v fast} {V : Coker v slow}

open EPI.ActualNormalConnecting
open BinaryFrame (OnDivisor Wspace LineFrame target obey along)
attribute [local instance] overClosed
open EPI.PolynomialJet
variable {i : Function.Injective v} {C : Realized K (strict v A)} {B₀ : Realized K (strict v B)}
  {σ : TestRow A → K} {Y : Actual v A f}



variable {n : ℕ} {m l : ℤ}

theorem ThroughArc.weaken (h : ThroughArc v D n m) (k : m ≤ l) :
    ThroughArc v D n l := by
  obtain ⟨W,t,e,u⟩ := h
  exact ⟨W,t,e,fun w g => (u w g).trans k⟩

theorem ThroughArc.generic (h : ThroughArc v D n m) :
    (genericDim (ordersOf D) (D.1.toNat+1) : ℤ) ≤ m := by
  obtain ⟨W,_,e,u⟩ := h
  exact (Int.ofNat_le.mpr (bounds e D n).1).trans (u n le_rfl)

theorem ThroughArc.optimal (h : ThroughArc v D n m) (d : 0 ≤ D.1)
    (k : m ≤ max 0 (euler D)) :
    ExactOnDisk v D n := by
  have g := upper_exact d (h.generic.trans k)
  have t := jet_euler d
  obtain ⟨W,o,e,u⟩ := h
  have b := u n le_rfl
  have j : finrank K (imageAt e D n) ≤ genericDim (ordersOf D) (D.1.toNat+1) := by
    rw [g.1]
    omega
  obtain ⟨l,r,f⟩ := minimum e j
  exact ⟨g.1,g.2,W,o,e,l,le_antisymm j (bounds e D n).1,r,f⟩

end
end EPI.Incidence.Coble.TwoWeights.Disk
