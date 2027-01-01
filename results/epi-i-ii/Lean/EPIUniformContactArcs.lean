import EPICentralOnePair
import EPINonzeroOptimalPair

/-! With exact nonzero contacts, one normalized arc per speed pair
suffices for every numerical system, even when compared to tests
using other obstruction classes. -/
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


def UniformArcs (v : Ten → K × K) (f s : Bin K)
    (u : TestRow fast → K) (l : TestRow slow → K) : Prop :=
  ∀ τ : Fin 4 ↪ Ten, ∃ (H : Germ.Chart) (k : Ten × Fin 2) (S : Columns K),
    H.four = τ ∧ Adapted v f s H k S ∧
    ∀ (q p : ℕ) (hq : 0 < q) (hp : 0 < p),
      ∃! W, ContactOrders v f s H k S q p (classOfRow v fast u) (classOfRow v slow l) W ∧
        SpecializesAll v (marksOf W) ∧ LinkedAll v f s W hq hp ∧
        ∃ e : Function.Injective (Disk.centres (marksOf W)),
          ∀ (D : Div) (a c n : ℕ), 0 ≤ D.1 → 0 < a → 0 < c → q*a ≤ n → p*c ≤ n →
            ∀ z w, Disk.Estimate e D n (planeCount D v f s z w q p a c)

theorem uniform_arcs {u : TestRow fast → K} {l : TestRow slow → K}
    (o : OnOneSurface v f s) (h : AllDisks v f s) (m : Optimal v f s u l) :
    UniformArcs v f s u l := by
  intro τ
  obtain ⟨H,k,S,r,t,sel⟩ := o.2.2.2.2.2 τ
  refine ⟨H,k,S,r,t,?_⟩
  intro q p hq hp
  obtain ⟨W,⟨b,x,y⟩,uniq⟩ := sel q p hq hp (classOfRow v fast u) (classOfRow v slow l)
  obtain ⟨e,g⟩ := (h q p hq hp W b.2.1.1 y).2
  refine ⟨W,⟨b,x,y,e,?_⟩,fun W' a => uniq W' ⟨a.1,a.2.1,a.2.2.1⟩⟩
  intro D a c n d ha hc i j z w
  obtain ⟨F,G⟩ := b.2.2.2.2
  exact Disk.estimate e d ((g u l F G D a c n d ha hc i j).upper.trans (m D q p a c z w))

theorem optimal_pair [Uncountable K] (o : OnOneSurface v f s) (h : AllDisks v f s) :
    ∃ u l, Optimal v f s u l ∧ classOfRow v fast u ≠ 0 ∧ classOfRow v slow l ≠ 0 ∧
      UniformArcs v f s u l := by
  obtain ⟨u,l,m,r,t⟩ := optimal_nonzero (v:=v) f s (by rw [o.2.2.2.1]; decide)
    (by rw [o.2.2.2.2.1]; decide)
  exact ⟨u,l,m,r,t,uniform_arcs o h m⟩

end
end EPI.Incidence.Coble.SmoothingWithArcs
