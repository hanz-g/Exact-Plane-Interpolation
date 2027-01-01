import EPI.SeamBlowBaseEnds

/-! The proper smooth marked family through the original sample and its actual geometric generic fibre on the same arc as both curves. -/
namespace EPI.Incidence.Coble.BlowBase
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPI.Incidence.Coble.ProjectiveMarks
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.PlaneBase
open EPIOneMarkedRees EPI.PolynomialJet EPI.Incidence.Coble.Cusp Image
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.Normal
variable {K : Type u} [Field K] {e : FieldOfDefinition →+* K}
variable {v₀ : Ten → Geometric K × Geometric K} {q s : H 2 (Geometric K)}
variable {Y : FastContacts.Family e v₀ q} {V : LocalDisk.Cover Y s}
variable {W₀ : Ten → Fin 2 → PowerSeries K}
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.LocalDisk

def MarkedFamily (e : FieldOfDefinition →+* K) (v : Ten → Geometric K × Geometric K)
    (W : Ten → Fin 2 → PowerSeries K) : Prop :=
  MarkedPlane W ∧ RadialChart.Charts W ∧
  (BlowCenter.exceptional W).IsRelativeEffectiveCartier (BlowCenter.family W) ∧
  SmoothOfRelativeDimension 1 (ExceptionalLine.toGround W) ∧
  IsProper (ExceptionalLine.toGround W) ∧
  Fiber W PowerSeries.constantCoeff (specialList e) ∧ Fiber W (genericMap K) (coordsOf v)

theorem marked [CharZero K] (m : ReesChange.MarkChanges V W₀) : MarkedFamily e v₀ W₀ := by
  have d := ProjectiveMarks.lifted m
  exact ⟨assembled d,RadialChart.charts d,ExceptionalLine.relative d,ExceptionalLine.smooth d,
    ExceptionalLine.proper W₀,reduction m,extension m⟩

theorem geometric_family [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, LocalModel e v f s P T ∧
      ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : LocalDisk.Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ ProperBridge.Complete V ∧ MarkedFamily e v W := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,l,a⟩ := ProperBridge.geometric_complete e
  exact ⟨v,f,s,P,T,H,μ,n,V,y,W,c,l,a,marked c.toMarkChanges⟩

theorem complex_family :
    ∃ v f s P T, LocalModel (Marked.embed ℂ) v f s P T ∧
      ∃ μ : Geometric ℂ, μ ≠ 0 ∧ ∃ V : LocalDisk.Cover T (μ • s), ∃ y W,
        Classified V P y W ∧ LabelFrame.Atlas V ∧ ProperBridge.Complete V ∧
        MarkedFamily (Marked.embed ℂ) v W := geometric_family _

end
end EPI.Incidence.Coble.BlowBase
