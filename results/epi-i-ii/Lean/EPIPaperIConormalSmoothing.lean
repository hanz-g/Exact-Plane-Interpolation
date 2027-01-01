import EPIConormalPairOnBlowup
import EPIPlaneTestOnOneArc
import EPIPaperICentralComparison

/-! Simultaneous conormal prescriptions and central comparisons
on one geometric smoothing of the original configuration. -/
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

theorem conormal_on [CharZero K] {e : FieldOfDefinition →+* K}
    {v : Ten → Geometric K × Geometric K} {f s : Bin (Geometric K)}
    {P : Fin 2 → Geometric K} {Z : FastContacts.Family e v f}
    (h : LocalModel e v f s P Z) : ConormalPair v f s :=
  conormal_pair (h.rigid.1.marks.inj (sites_injective e)) h.fast_smooth.actual h.smooth.actual
    h.rigid.2.1 h.rigid.2.2.1 (all_frames h)

def AllDisks (v : Ten → K × K) (f s : Bin K) : Prop :=
  ∀ (q p : ℕ) (hq : 0 < q) (hp : 0 < p) (W : Germ.Variables → PowerSeries K),
    Disk.centres (Germ.marksOf W) = v → LinkedAll v f s W hq hp →
    Disk.SectionBounds (Germ.marksOf W) fast slow (Germ.fastOf W) (Germ.slowOf W) hq hp ∧
    Disk.Tests v f s W q p

theorem all_disks [Infinite K] {v : Ten → K × K} {f s : Bin K}
    (e : Function.Injective v) (X : Actual v fast f) (Y : Actual v slow s)
    (pr : Prime f) (sep : ¬ f ∣ s) : AllDisks v f s := by
  intro q p hq hp W h z
  have cop := pr.irreducible.isRelPrime_iff_not_dvd.mpr sep
  obtain ⟨fx,sy,ts,tt,_⟩ := z
  refine ⟨?_,Disk.all_tests e X Y cop h hq hp fx sy ts tt⟩
  subst v f s
  exact Disk.section_bounds e X Y cop hq hp

def BothCurves (e : FieldOfDefinition →+* K) : Prop :=
  ∃ v f s P Z, ∃ h : LocalModel e v f s P Z,
    OnOneSurface v f s ∧ ConormalPair v f s ∧ AllDisks v f s ∧
      CentralComparison h.fast_smooth.actual h.smooth.actual

theorem both_curves [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) : BothCurves e := by
  obtain ⟨v,f,s,P,Z,h⟩ := geometric_model e
  exact ⟨v,f,s,P,Z,h,on_smoothing h,conormal_on h,
    all_disks (h.rigid.1.marks.inj (sites_injective e)) h.fast_smooth.actual h.smooth.actual
      h.fast_prime h.separate.1,central_on h⟩

theorem complex_conormal : BothCurves (Marked.embed ℂ) := both_curves _

end
end EPI.Incidence.Coble.SmoothingWithArcs
