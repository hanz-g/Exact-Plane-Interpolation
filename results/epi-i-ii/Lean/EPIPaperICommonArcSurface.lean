import EPIPaperICommonAllRepresentatives

/-! The proper flat family used to test the two extensions. Includes the actual closed and generic blow ups on the indicated sections. -/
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

structure ArcSurface (v : Ten → K × K) (b : Ten → PowerSeries K × PowerSeries K) : Prop where
  marked : MarkedPlane (Hartogs.coordinates b)
  charts : RadialChart.Charts (Hartogs.coordinates b)
  proper : IsProper (BlowCenter.family (Hartogs.coordinates b))
  flat : Flat (BlowCenter.family (Hartogs.coordinates b))
  closed : BlowBase.Fiber (Hartogs.coordinates b) constantCoeff (Hartogs.coordinates v)
  generic : BlowBase.Fiber (Hartogs.coordinates b) (inc K)
    (Hartogs.coordinates (reduceMarks (inc K) b))

theorem arc_surface (i : Function.Injective v) (t : centres b = v) :
    ArcSurface v b := by
  subst v
  have d := series_sep i
  have c := RadialChart.charts d
  exact ⟨assembled d,c,c.1.2.1,c.2.2.1,BlowBase.fiber _ d (mark_change _ _),
    BlowBase.fiber _ d (mark_change _ _)⟩

structure TestedArc (i : Function.Injective v) (X : Actual v fast f) (Y : Actual v slow s)
    (H : Germ.Chart) (k : Ten × Fin 2) (J : Columns K)
    (hq : 0 < q) (hp : 0 < p) (U : Coker v fast) (V : Coker v slow)
    (W : Variables → PowerSeries K) : Prop where
  contacts : ContactOrders v f s H k J q p U V W
  surface : ArcSurface v (marksOf W)
  specializes : SpecializesAll v (marksOf W)
  linked : LinkedAll v f s W hq hp
  residual : ResidualTests i X Y W q p U V
  finite : Tests v f s W q p

theorem tested_arc [Infinite K] (i : Function.Injective v)
    (X : Actual v fast f) (Y : Actual v slow s) (pr : Prime f) (sep : ¬ f ∣ s)
    {hq : 0 < q} {hp : 0 < p}
    (h : ContactOrders v f s H k J q p U V W)
    (t : SpecializesAll v (marksOf W)) (z : LinkedAll v f s W hq hp) :
    TestedArc i X Y H k J hq hp U V W := by
  have o : centres (marksOf W) = v := h.2.1.1
  have g := all_disks i X Y pr sep q p hq hp W o z
  exact ⟨h,arc_surface i o,t,z,residual_tests i X Y (pr.irreducible.isRelPrime_iff_not_dvd.mpr sep)
    h z,g.2⟩

end
end EPI.Incidence.Coble.TwoWeights.Disk
