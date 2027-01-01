import EPIPaperICommonFastModelExtensionOnCurve

/-! I, §7.5. The generic row has the prescribed determinant. Both inverse images of the marked chart are affine. -/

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
/-! I, §7.5. Bundle the two actual pullbacks as invertible sheaves so the row retains its middle term definitionally. -/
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
    {mLoop : Ten → ℤ} {L : LongModel n mLoop z lam} {S : ShortModel n mLoop μ' σ₀}
open EPI.FastChain.Coarse
variable {B} (F : Auxiliary B e₀ f₀ L S)
open TwoWeights.BridgeComparison
variable {G : Graphs s₀} {C : LineBundleClass y.target} {M : InvertibleSheaf Y}
    (H : TotalLine B G e₀ f₀ C (fun _ => 1) M)
variable {C₀ : LineBundleClass y.target} {T₀ : InvertibleSheaf Y}
    (J : TotalLine B G e₀ f₀ C₀ m T₀)
open EPI.FastChain.Overlap (entry lift_row Realization frames_for_extension framedPull)
variable {F H J} {r₀ : ℕ} (C₁ : ExtensionCover F H J r₀)
open Scheme.Modules MonoidalCategory
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)

theorem Auxiliary.ends (F : Auxiliary B e₀ f₀ L S)
    (H : TotalLine B G e₀ f₀ C (fun _ => 1) M) (r : ℕ) :
    let A := (Scheme.Modules.pullback γ).obj (dualOf (F.obj r))
    let D := (Scheme.Modules.pullback γ).obj (product (F.obj r) H.obj)
    isInvertible Y A ∧ isInvertible Y D ∧ Nonempty (A ⊗ D ≅ M.obj) := by
  obtain ⟨A,D,⟨a⟩,⟨b⟩,⟨e⟩⟩ := F.lines H r
  exact ⟨(isInvertible Y).prop_of_iso a.symm A.property,
    (isInvertible Y).prop_of_iso b.symm D.property,⟨(a ⊗ᵢ b) ≪≫ e⟩⟩

def Auxiliary.subline (F : Auxiliary B e₀ f₀ L S) (r : ℕ) : InvertibleSheaf Y :=
  ⟨(Scheme.Modules.pullback γ).obj (dualOf (F.obj r)),by
    have : (F.obj r).IsFinitePresentation := B.aux_finite _ _
    have := flat_fraction (q:=q)
    obtain ⟨A,⟨e⟩,_⟩ := (F.fraction r).dual
    exact (isInvertible Y).prop_of_iso e.symm A.property⟩

def Auxiliary.quotientLine (F : Auxiliary B e₀ f₀ L S)
    (H : TotalLine B G e₀ f₀ C (fun _ => 1) M) (r : ℕ) : InvertibleSheaf Y :=
  ⟨(Scheme.Modules.pullback γ).obj (product (F.obj r) H.obj),(F.ends H r).2.1⟩

def Auxiliary.determinant (F : Auxiliary B e₀ f₀ L S)
    (H : TotalLine B G e₀ f₀ C (fun _ => 1) M) (r : ℕ) :
    (F.subline r).obj ⊗ (F.quotientLine H r).obj ≅ M.obj :=
  (F.ends H r).2.2.some
end

section
/-! I, §7.5. The fraction curve is an open subscheme. The two inverse images of the chart are affine. -/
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
    {mLoop : Ten → ℤ} {L : LongModel n mLoop z lam} {S : ShortModel n mLoop μ' σ₀}
open EPI.FastChain.Coarse
variable {B} (F : Auxiliary B e₀ f₀ L S)
open TwoWeights.BridgeComparison
variable {G : Graphs s₀} {C : LineBundleClass y.target} {M : InvertibleSheaf Y}
    (H : TotalLine B G e₀ f₀ C (fun _ => 1) M)
variable {C₀ : LineBundleClass y.target} {T₀ : InvertibleSheaf Y}
    (J : TotalLine B G e₀ f₀ C₀ m T₀)
open EPI.FastChain.Overlap (entry lift_row Realization frames_for_extension framedPull)
variable {F H J} {r₀ : ℕ} (C₁ : ExtensionCover F H J r₀)

omit [CharZero K] [IsAlgClosed K] in
include q in
theorem fraction_immersion : IsOpenImmersion γ := by
  have : IsLocalization.Away (PowerSeries.X : PowerSeries K) (Laurent K) :=
    EPI.ActualPrincipalGenericFibre.powerSeries_fractionRing_isAway_X K
  exact MorphismProperty.of_isPullback q.flip
    (IsOpenImmersion.of_isLocalization (PowerSeries.X : PowerSeries K))

omit [CharZero K] [IsAlgClosed K] in
include q in
theorem fraction_affine : IsAffineHom γ :=
  MorphismProperty.of_isPullback q.flip inferInstance

theorem ExtensionCover.affine_both :
    IsAffineOpen (B.i ⁻¹ᵁ C₁.U) ∧ IsAffineOpen (γ ⁻¹ᵁ C₁.U) := by
  have := fraction_affine (q:=q)
  exact ⟨C₁.affine.preimage B.i,C₁.affine.preimage γ⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
