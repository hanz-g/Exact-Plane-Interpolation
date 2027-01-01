import EPIPaperICommonSharpDisk

/-! Necessary and sufficient numerical window for the two branches of the linked estimate. -/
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



def linkedTarget (v : Ten → K × K) (D T : Div) (u w : ℤ) : ℤ :=
  max ((h0 v (T-fast):ℤ)+u) ((h0 v (T-slow):ℤ)+pair T slow-(euler T-euler D)+w)

def Room (D T : Div) (x y : ℤ) : Prop :=
  let pos := max 0 (euler D)
  let neg := max 0 (-euler D)
  let δ := euler T - euler D
  x ≤ pos ∧ y ≤ neg ∧ pair T slow + y - pos ≤ δ ∧ δ ≤ pair T fast - 1 + neg - x

def excess (v : Ten → K × K) (D : Div) : ℤ :=
  (h0 v D:ℤ) - max 0 (euler D)

private theorem window (m d f g x y : ℤ) :
    max (max 0 (m+d-f+1)+x) (max 0 (m+d-g)+g-d+y) ≤ max 0 m ↔
      x ≤ max 0 m ∧ y ≤ max 0 (-m) ∧ g+y-max 0 m ≤ d ∧ d ≤ f-1+max 0 (-m)-x := by
  omega

theorem linked_iff (v : Ten → K × K) (D T : Div) (u w : ℤ) :
    linkedTarget v D T u w ≤ max 0 (euler D) ↔
      Room D T (u + excess v (T-fast)) (w + excess v (T-slow)) := by
  apply Iff.trans _ (window (euler D) (euler T-euler D) (pair T fast) (pair T slow)
    (u + excess v (T-fast)) (w + excess v (T-slow)))
  unfold linkedTarget excess
  rw [euler_fast,euler_slow,show euler D + (euler T - euler D) = euler T by omega]
  omega

theorem usual_window {d : ℕ} (hf : euler T - euler D + d ≤ pair T fast - 1)
    (hs : pair T slow ≤ euler T - euler D) (r : (d:ℤ) ≤ max 0 (euler D))
    (f : (h0 v (T-fast):ℤ) ≤ max 0 (euler (T-fast)))
    (s : (h0 v (T-slow):ℤ) ≤ max 0 (euler (T-slow))) :
    linkedTarget v D T d 0 ≤ max 0 (euler D) := by
  rw [linked_iff]
  unfold Room excess
  dsimp only
  omega

end
end EPI.Incidence.Coble.TwoWeights.Disk
