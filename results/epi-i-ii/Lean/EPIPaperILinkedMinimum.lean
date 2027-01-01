import EPILinkedActualTests
import EPISharpDiskCriterion

/-! Equation (3.5) and exact interpolation, with stable actual sections, on the same smoothing. -/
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

open TangentBase (ConormalPair conormal_pair)

open Germ
variable {v : Ten → K × K} {f s : Bin K}
  {D T : Div} {a c q p : ℕ} {es ef ts : ℤ}

theorem Witness.lower {u : TestRow fast → K} {l : TestRow slow → K}
    (w : Witness D v f s q p a c u l) :
    genericDim (ordersOf D) (D.1.toNat+1) ≤ planeCount D v f s u l q p a c := by
  obtain ⟨W,_,_,_,e,g⟩ := w
  have r := g _ (le_max_left _ _) (le_max_right _ _)
  exact r.lower.trans r.upper

def ExactOnDisk (v : Ten → K × K) (D : Div) (n : ℕ) : Prop :=
  genericDim (ordersOf D) (D.1.toNat+1) = tri (D.1.toNat+1) - jetLength (ordersOf D) ∧
  PrimeTest (ordersOf D) (D.1.toNat+1) ∧
  ∃ W : Variables → PowerSeries K, Disk.centres (marksOf W) = v ∧
    ∃ e : Function.Injective (Disk.centres (marksOf W)), Disk.Optimal e D n

theorem Witness.exact {u : TestRow fast → K} {l : TestRow slow → K}
    (w : Witness D v f s q p a c u l) (d : 0 ≤ D.1)
    (h : (planeCount D v f s u l q p a c : ℤ) ≤ max 0 (euler D)) :
    ExactOnDisk v D (max (q*a) (p*c)) := by
  have g := upper_exact d ((Int.ofNat_le.mpr w.lower).trans h)
  obtain ⟨W,hv,_,_,e,R⟩ := w
  exact ⟨g.1,g.2,W,hv,e,Disk.optimal e (R _ (le_max_left _ _) (le_max_right _ _)) (by omega)⟩

theorem proposition_three_two [Infinite K] (o : OnOneSurface v f s) (h : AllDisks v f s)
    (X : Actual v fast f) (Y : Actual v slow s) (pr : Prime f) (sep : ¬ f ∣ s)
    (d : 0 ≤ D.1) (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (e : TwoWeights.remainder D a c = T) (ta : fast.1 ≤ T.1) (tb : slow.1 ≤ T.1)
    (st : SlowChoice Y D f q p a c (pair T slow) es) (ft : FastChoice X D T s q p a c ef) :
    (genericDim (ordersOf D) (D.1.toNat+1) : ℤ) ≤ Target v T ef es (pair T slow) ∧
    (euler T - euler D = ef + es → pair T slow ≤ ef + es → ef + es ≤ pair T fast - 1 →
      (finrank K (sections v (T-fast)) : ℤ) ≤ max 0 (euler (T-fast)) →
      (finrank K (sections v (T-slow)) : ℤ) ≤ max 0 (euler (T-slow)) →
      ExactOnDisk v D (max (q*a) (p*c))) := by
  obtain ⟨l,u,y,w⟩ := linked_actual o h X Y pr sep d hq hp ha hc e ta tb st ft
  exact ⟨(Int.ofNat_le.mpr w.lower).trans y,fun z m n i j =>
    w.exact d (y.trans (target_euler z m n i j))⟩

end
end EPI.Incidence.Coble.SmoothingWithArcs
