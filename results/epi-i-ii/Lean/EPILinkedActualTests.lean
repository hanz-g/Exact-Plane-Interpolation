import EPIPaperIConormalSmoothing
import EPISlowThenFast

/-! The two central tests select one disk, independent of the eventual truncation order. -/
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

def Witness (D : Div) (v : Ten → K × K) (f s : Bin K)
    (q p a c : ℕ) (u : TestRow fast → K) (l : TestRow slow → K) : Prop :=
  ∃ W : Variables → PowerSeries K, Disk.centres (marksOf W) = v ∧
    leadingClass v fast q (marksOf W) (fstEq W) = classOfRow v fast u ∧
    leadingClass v slow p (marksOf W) (sndEq W) = classOfRow v slow l ∧
    ∃ e : Function.Injective (Disk.centres (marksOf W)), ∀ n, q*a ≤ n → p*c ≤ n →
      Disk.Estimate e D n (planeCount D v f s u l q p a c)

theorem witness (o : OnOneSurface v f s) (h : AllDisks v f s)
    (d : 0 ≤ D.1) (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (u : TestRow fast → K) (l : TestRow slow → K) :
    Witness D v f s q p a c u l := by
  obtain ⟨H,k,M,_,_,sel⟩ := o.2.2.2.2.2 (Fin.castLEEmb (by decide : 4 ≤ 10))
  obtain ⟨W,⟨t,_,j⟩,_⟩ := sel q p hq hp (classOfRow v fast u) (classOfRow v slow l)
  obtain ⟨e,g⟩ := (h q p hq hp W t.2.1.1 j).2
  obtain ⟨r,w⟩ := t.2.2.2.2
  exact ⟨W,t.2.1.1,r,w,e,fun n => g u l r w D a c n d ha hc⟩

theorem linked_actual [Infinite K] (o : OnOneSurface v f s) (h : AllDisks v f s)
    (X : Actual v fast f) (Y : Actual v slow s) (pr : Prime f) (sep : ¬ f ∣ s)
    (d : 0 ≤ D.1) (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (e : TwoWeights.remainder D a c = T) (ta : fast.1 ≤ T.1) (tb : slow.1 ≤ T.1)
    (st : SlowChoice Y D f q p a c ts es) (ft : FastChoice X D T s q p a c ef) :
    ∃ (l : TestRow slow → K) (u : TestRow fast → K),
      (planeCount D v f s u l q p a c : ℤ) ≤ Target v T ef es ts ∧
      Witness D v f s q p a c u l := by
  obtain ⟨H,k,M,_,t,_⟩ := o.2.2.2.2.2 (Fin.castLEEmb (by decide : 4 ≤ 10))
  obtain ⟨l,u,y⟩ := slow_first X Y D t pr sep hq hp ha hc e ta tb st ft
  exact ⟨l,u,y,witness o h d hq hp ha hc u l⟩

end
end EPI.Incidence.Coble.SmoothingWithArcs
