import EPI.SeamRelativeCurveSurface

/-! Both projective divisors and both strict curves are relative effective Cartier on the same disc. -/
namespace EPI.Incidence.Coble.RelativeCurve
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open EPI.Incidence.Coble.Hypersurface EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.Copies (SpecOf)
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec)
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.RadialChart
open EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.MovingForm
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.PlaneOverlap
open EPIOneMarkedRees EPI.PolynomialJet Image

variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {W : Ten → Fin 2 → PowerSeries K} {j : Ten} {P : Fin 2 → Geometric K}
open EPI.Incidence.Coble.CenterMeet
structure Family (V : Cover Y s) (W : Ten → Fin 2 → PowerSeries K) : Prop
    extends StrictCurve.Global V W where
  chart : SeamAffine.GlobalCharts V
  plane : Both (MovingForm.fast V) (MovingForm.slow V) (base (PowerSeries K))
  surface : Both (fastIdeal V W) (slowIdeal V W) (family W)

theorem relative_family [CharZero K] [IsAlgClosed K] (a : StrictCurve.Global V W) : Family V W :=
  let b := SeamAffine.all_charts a.changes
  ⟨a,b,in_plane a.equations b,on_surface a⟩

theorem flat_pair (a : Family V W) :
    Flat ((fastIdeal V W).subschemeι ≫ family W) ∧
    Flat ((slowIdeal V W).subschemeι ≫ family W) := ⟨a.surface.1.flat,a.surface.2.flat⟩

theorem geometric [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, LocalModel e v f s P T ∧
      ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ ProperBridge.Complete V ∧
        BlowBase.MarkedFamily e v W ∧ Family V W := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,l,a,m,u⟩ := StrictCurve.geometric e
  exact ⟨v,f,s,P,T,H,μ,n,V,y,W,c,l,a,m,relative_family u⟩

theorem complex :
    ∃ v f s P T, LocalModel (Marked.embed ℂ) v f s P T ∧
      ∃ μ : Geometric ℂ, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ ProperBridge.Complete V ∧
        BlowBase.MarkedFamily (Marked.embed ℂ) v W ∧ Family V W := geometric _

end
end EPI.Incidence.Coble.RelativeCurve
