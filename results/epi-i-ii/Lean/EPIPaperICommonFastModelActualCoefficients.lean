import EPIPaperICommonFastModelAuxiliaryLine
import EPIPaperICommonCoarseExtensionLines

/-! I, §7.5. The extension coefficient on the ramified family, both completed characters and the generic determinant. -/

namespace EPI.Incidence.Coble.AlgebraicGerm.FastModel
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.ActualNormalConnecting
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TwoWeights.BinaryFrame
universe u
variable {K : Type u} [Field K]
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open ModifiedCentre (gentleStrict swiftStrict actual_swift_strict_cartier actual_swift_model_conormal)
open Thickness (diskMap baseMap)
open ActualSecondGeometry TwoWeights TwoWeights.Applications
open EPIOneMarkedRees Hartogs
attribute [local instance] overClosed Hartogs.over
attribute [local instance 2100] Field.toCommRing
variable [CharZero K] [IsAlgClosed K]
    {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
    {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
    {μ : Geometric K} {V : Cover T (μ • s)}
    {W : Ten → Fin 2 → PowerSeries K} {t : BlowBase.central e ⟶ Surface W}
    {a : FiberEquation.Complete V W}
    {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
    {A : MarkedRows v f s}
open SpecialUnion (swiftPiece)
open ModifiedCentre (Old)
open CenterMeet
variable {P : Fin 2 → Geometric K} {y : Input → PowerSeries K}
open SpecialUnion (special swiftBridge)
open EPI.FastChain.LineCover (origin)
open IsLocalRing
variable {σ : SpecOf (PowerSeries K) ⟶ (swiftStrict V t).subscheme}
open FastContacts RulingPoint TauCeti.AlgebraicGeometry.Chow
open EPI.Mixed EPI.Elliptic
open EPI.FastChain (bigLoop smallLoop stretch along across dot)
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t)}
    {θ : (FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t}
open SpecialUnion (parametrization)
variable (o : Old a h) (l : LabelFrame.Atlas V) (d : ModifiedFamily.Simultaneous a h)
  (r : CurveField.Rational V) (g : Diagram a h ψ θ)
attribute [local instance] CurveEuler.groundOver
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

section
/-! I, §7.5. Both charts of A and the actual generic line factors of M on the fixed model. -/
open ProjCoordinates (space ground)
variable {x : MarkedFamily A a h}
    {p : Pencil (poleLine x.markedCartier 4) x.section₀.ker.support.compl}
    {y : Contracted p (baseMap (swiftStrict V t) (diskMap V t))}
variable {Z : Scheme.{u}} {k : Z ⟶ y.target} {b : Z ⟶ SpecOf K}
open EPI.FastChain.Coordinate
open EPI.FastChain.Thickness (Configuration)
open EPI.FastChain.Thickness (Identified Measured longRoute shortRoute)
open EPI.FastChain.Plumbing (Lift Presented localBase)
variable [IsSeparated b] [IsClosedImmersion k]
    [IsLocallyNoetherian y.target]
open EPI.FastChain.Plumbing (powerBase Uniformization specializeAt transport branch_over fourth_over)
variable {u : OriginalFrame x y ψ k b} {R : Scheme.{u}} {w : R ⟶ y.target}
    {π : R ⟶ SpecOf (PowerSeries K)} {j : Z ⟶ R} {n : ℕ} {hn : n ≠ 0}
open EPI.FastChain.Plumbing (finite_change marked_generic fixed_fibre fixed_mark)
variable {Y : Scheme.{u}} {γ : Y ⟶ R} {α : Y ⟶ SpecOf (Laurent K)}
open EPI.FastChain.Descent
variable {s₀ : OriginalNodes x y u} {D : IsPullback w π y.base (powerBase K hn)}
    {q : IsPullback γ α π (PlaneBase.ofRing (algebraMap (PowerSeries K) (Laurent K)))}
    (B : Ramified s₀ D q)
    {ξ η : K} {j₀ j₁ : ℕ}
attribute [local instance] Ramified.closed
open TwistedNode
open EPI.FastChain (inner inner_succ left right LongModel ShortModel)
variable {e₀ : IsPrimitiveRoot ξ (16*n)} {f₀ : IsPrimitiveRoot η (6*n)}
    {m : Ten → ℤ} {z μ' : ℤ} {lam σ₀ : ℚ}
    {L : LongModel n m z lam} {S : ShortModel n m μ' σ₀}
open EPI.FastChain.Coarse
variable {B} (F : Auxiliary B e₀ f₀ L S)

theorem Auxiliary.charts (r : ℕ) :
    Nonempty (EPI.FastChain.Coarse.Chart B.charts.long e₀ (F.obj r) F.long) ∧
    Nonempty (EPI.FastChain.Coarse.Chart B.charts.short f₀ (F.obj r) F.short) := by
  have := B.proper
  have : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian π
  exact ⟨twisted_ideal _ _ (poleLine B.mark_cartier r) F.l F.hl,
    twisted_ideal _ _ (poleLine B.mark_cartier r) F.s F.hs⟩

variable {G : Graphs s₀} {C : LineBundleClass y.target} {M : InvertibleSheaf Y}
    (H : TotalLine B G e₀ f₀ C (fun _ => 1) M)

open MonoidalCategory in
theorem Auxiliary.lines (r : ℕ) :
    ∃ D Q : InvertibleSheaf Y,
      Nonempty ((Scheme.Modules.pullback γ).obj (dualOf (F.obj r)) ≅ D.obj) ∧
      Nonempty ((Scheme.Modules.pullback γ).obj (product (F.obj r) H.obj) ≅ Q.obj) ∧
      Nonempty (D.obj ⊗ Q.obj ≅ M.obj) := by
  have := B.proper
  have : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian π
  have : (F.obj r).IsFinitePresentation := B.aux_finite _ _
  have := flat_fraction (q:=q)
  exact (F.fraction r).extension_lines ⟨M,⟨H.generic⟩,rfl⟩
end

section
/-! I, §7.5. The extension coefficient sheaf on the actual total family for all marked twists. -/
open ProjCoordinates (space ground)
variable {x : MarkedFamily A a h}
    {p : Pencil (poleLine x.markedCartier 4) x.section₀.ker.support.compl}
    {y : Contracted p (baseMap (swiftStrict V t) (diskMap V t))}
variable {Z : Scheme.{u}} {k : Z ⟶ y.target} {b : Z ⟶ SpecOf K}
open EPI.FastChain.Coordinate
open EPI.FastChain.Thickness (Configuration)
open EPI.FastChain.Thickness (Identified Measured longRoute shortRoute)
open EPI.FastChain.Plumbing (Lift Presented localBase)
variable [IsSeparated b] [IsClosedImmersion k]
    [IsLocallyNoetherian y.target]
open EPI.FastChain.Plumbing (powerBase Uniformization specializeAt transport branch_over fourth_over)
variable {u : OriginalFrame x y ψ k b} {R : Scheme.{u}} {w : R ⟶ y.target}
    {π : R ⟶ SpecOf (PowerSeries K)} {j : Z ⟶ R} {n : ℕ} {hn : n ≠ 0}
open EPI.FastChain.Plumbing (finite_change marked_generic fixed_fibre fixed_mark)
variable {Y : Scheme.{u}} {γ : Y ⟶ R} {α : Y ⟶ SpecOf (Laurent K)}
open EPI.FastChain.Descent
variable {s₀ : OriginalNodes x y u} {D : IsPullback w π y.base (powerBase K hn)}
    {q : IsPullback γ α π (PlaneBase.ofRing (algebraMap (PowerSeries K) (Laurent K)))}
    (B : Ramified s₀ D q)
    {ξ η : K} {j₀ j₁ : ℕ}
attribute [local instance] Ramified.closed
open TwistedNode
open EPI.FastChain (inner inner_succ left right LongModel ShortModel)
variable {e₀ : IsPrimitiveRoot ξ (16*n)} {f₀ : IsPrimitiveRoot η (6*n)}
    {m : Ten → ℤ} {z μ' : ℤ} {lam σ₀ : ℚ}
    {L : LongModel n m z lam} {S : ShortModel n m μ' σ₀}
open EPI.FastChain.Coarse
variable {B} (F : Auxiliary B e₀ f₀ L S)
variable {G : Graphs s₀} {C : LineBundleClass y.target} {M : InvertibleSheaf Y}
    (H : TotalLine B G e₀ f₀ C (fun _ => 1) M)

/-- Simultaneous data for the extension coefficient on the actual
total curve. A is the marked twist of the chosen auxiliary ideal. -/
theorem Auxiliary.coefficient (r : ℕ) :
    let P := classes (F.obj r) H.obj
    P.IsFinitePresentation ∧ Regular P ∧
    Along γ P ((LineBundleClass.mk M)⁻¹ * (F.generic r ^ 2)⁻¹) ∧
    Nonempty (EPI.FastChain.Coarse.Chart B.charts.long e₀ P
      (contribution (longWeight n) (fun _ => 1) - 2*F.long)) ∧
    Nonempty (EPI.FastChain.Coarse.Chart B.charts.short f₀ P
      (contribution (shortWeight n) (fun _ => 1) - 2*F.short)) := by
  have := B.proper
  have : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian π
  have : (F.obj r).IsFinitePresentation := B.aux_finite _ _
  have := H.finite
  have := flat_fraction (q:=q)
  obtain ⟨⟨a⟩,⟨b⟩⟩ := F.charts r
  refine ⟨finite_classes,regular_classes _ _,(F.fraction r).classes ⟨M,⟨H.generic⟩,rfl⟩,?_ ,?_⟩
  · exact ⟨reindex _ _ (congrArg (· - 2*(F.long:ℤ)) (neg_neg _))
      (classes_chart _ _ a H.long)⟩
  exact ⟨reindex _ _ (congrArg (· - 2*(F.short:ℤ)) (neg_neg _))
    (classes_chart _ _ b H.short)⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
