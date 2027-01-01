import EPI.SeamMovingFormEnds

/-! A single formal arc with projective equations over the disc and prescribed scheme-theoretic fibres. -/
namespace EPI.Incidence.Coble.MovingForm
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies (SpecOf)
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec)
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.ReesChange EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.Hypersurface
open EPIOneMarkedRees EPI.PolynomialJet Image
variable {K : Type u} [Field K] {R : Type u} [CommRing R]
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
open EPI.Incidence.Coble.CenterMeet
structure Equations (V : Cover Y s) : Prop where
  fast_local : ∀ i, (fast V).comap (ProjCoordinates.inclusion _ (axis i)) =
    principal (whole (swift V i))
  slow_local : ∀ i, (slow V).comap (ProjCoordinates.inclusion _ (axis i)) =
    principal (whole (gentle V i))
  fast_special : (fast V).comap (BlowBase.planeMap PowerSeries.constantCoeff) =
    Hypersurface.ideal (fast_residual_degree V)
  slow_special : (slow V).comap (BlowBase.planeMap PowerSeries.constantCoeff) =
    Hypersurface.ideal V.sextic.degree
  fast_geometric : (fast V).comap (BlowBase.planeMap (genericMap K)) =
    Hypersurface.ideal (ValuedArc.form_degree 67 q)
  slow_geometric : (slow V).comap (BlowBase.planeMap (genericMap K)) =
    Hypersurface.ideal (ValuedArc.form_degree 6 s)

theorem equations (V : Cover Y s) (a : q.totalDegree ≤ 67) (b : s.totalDegree ≤ 6) :
    Equations V :=
  ⟨fast_read V a,slow_read V b,special_fast V,special_slow V,generic_fast_ideal V,
    generic_slow_ideal V⟩

theorem geometric [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, LocalModel e v f s P T ∧
      ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ ProperBridge.Complete V ∧
        BlowBase.MarkedFamily e v W ∧ Equations V := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,l,a,m⟩ := BlowBase.geometric_family e
  exact ⟨v,f,s,P,T,H,μ,n,V,y,W,c,l,a,m,equations V (mem_sections.mp H.fast_mem).1 c.degree⟩

theorem complex :
    ∃ v f s P T, LocalModel (Marked.embed ℂ) v f s P T ∧
      ∃ μ : Geometric ℂ, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ ProperBridge.Complete V ∧
        BlowBase.MarkedFamily (Marked.embed ℂ) v W ∧ Equations V := geometric _

end
end EPI.Incidence.Coble.MovingForm
