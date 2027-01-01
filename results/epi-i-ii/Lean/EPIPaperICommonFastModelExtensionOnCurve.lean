import EPIPaperICommonFastModelOneOverlap
import EPIPaperICommonOverlapSimultaneousTrivialization

/-! I, §7.5. A marked cover for all three frames. Lift each specified special entry to an extension on the actual ramified family with both fibre splittings. -/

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
/-! I, §7.5. The chosen graphs and both original layers supply the same affine extension cover. -/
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

/-- An ordinary affine chart around the entire marked section,
together with the actual three generators on that chart. -/
structure ExtensionCover (r : ℕ) where
  U : R.Opens
  smooth : U ≤ B.U
  graphs : U ≤ G.ordinary w
  auxiliary : U ≤ (F.I*F.J).support.compl
  affine : IsAffineOpen U
  contains : ⊤ ≤ B.σ ⁻¹ᵁ U
  covers : U ⊔ B.σ.ker.support.compl = ⊤
  sub : LineFrame (dualOf (F.obj r)) U
  quotient : LineFrame (product (F.obj r) H.obj) U
  scalar : LineFrame J.obj U

theorem Auxiliary.extension_cover (g : ⊤ ≤ B.σ ⁻¹ᵁ G.ordinary w) (r : ℕ) :
    Nonempty (ExtensionCover F H J r) := by
  have := B.proper
  have : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian π
  have : (F.obj r).IsFinitePresentation := B.aux_finite _ _
  obtain ⟨O,t,a,b,_,l,_⟩ := F.cover g
  obtain ⟨z,d⟩ := F.common G O a b r H.signed
  have h : B.σ (closedPoint (PowerSeries K)) ∈ O := l trivial
  obtain ⟨V,i,j,⟨x⟩,⟨y⟩,⟨z⟩⟩ :=
    frames_for_extension z d (F.common G O a b r J.signed).2 h
  obtain ⟨U,v,A,m,c,_⟩ := B.inside_affine i
  exact ⟨⟨U,v.trans (j.trans t),v.trans (j.trans a),v.trans (j.trans b),A,m,c,
    x.restrict (homOfLE v),y.restrict (homOfLE v),z.restrict (homOfLE v)⟩⟩
end

section
/-! I, §7.5. Lift a prescribed shear on the marked special curve to a coherent extension over the trait. -/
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

abbrev ExtensionCover.overlap := C₁.U ⊓ B.σ.ker.support.compl

abbrev ExtensionCover.cocycle (c : Γ(R,C₁.overlap)) :=
  entry (O:=B.σ.ker.support.compl) C₁.sub C₁.quotient c

abbrev ExtensionCover.fibreEntry {X : Scheme.{u}} (g : X ⟶ R) (c : Γ(X,g ⁻¹ᵁ C₁.overlap)) :=
  entry (O:=g ⁻¹ᵁ B.σ.ker.support.compl)
    (C₁.sub.onPreimage g) (C₁.quotient.onPreimage g) c

structure LiftedExtension (t : Γ(Z,B.i ⁻¹ᵁ C₁.overlap)) where
  c : Γ(R,C₁.overlap)
  reduces : B.i.app C₁.overlap c = t
  row : EPI.ExtRow (dualOf (F.obj r₀)) (product (F.obj r₀) H.obj)
  finite : row.E.IsFinitePresentation
  realization : Realization row (C₁.cocycle c)

theorem ExtensionCover.lift (t : Γ(Z,B.i ⁻¹ᵁ C₁.overlap)) :
    Nonempty (LiftedExtension C₁ t) := by
  have := B.proper
  have : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian π
  have : (F.obj r₀).IsFinitePresentation := B.aux_finite _ _
  have := H.finite
  have := finite_dual (F.obj r₀)
  have := finite_product (F.obj r₀) H.obj
  obtain ⟨c,D,R,e,d,_⟩ := lift_row C₁.sub C₁.quotient B.i C₁.covers
    (F.lift_transition H r₀ C₁.U C₁.affine).2 t
  exact ⟨⟨c,e,D,d,R⟩⟩
end

section
/-! I, §7.5. Both fibres of the coherent extension with their actual frames and entries. -/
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
variable {C₁} {t₀ : Γ(Z,B.i ⁻¹ᵁ C₁.overlap)} (P₀ : LiftedExtension C₁ t₀)
open Scheme.Modules

abbrev LiftedExtension.special := P₀.realization.pullRow B.i C₁.covers
abbrev LiftedExtension.generic := P₀.realization.pullRow γ C₁.covers

def LiftedExtension.onSpecial :
    Realization (U:=B.i ⁻¹ᵁ C₁.U) (O:=B.i ⁻¹ᵁ B.σ.ker.support.compl)
      P₀.special (C₁.fibreEntry B.i t₀) :=
  Eq.mp (congrArg (fun z => Realization (U:=B.i ⁻¹ᵁ C₁.U) (O:=B.i ⁻¹ᵁ B.σ.ker.support.compl)
      P₀.special (C₁.fibreEntry B.i z)) P₀.reduces)
    (framedPull C₁.sub C₁.quotient B.i P₀.realization C₁.covers)

def LiftedExtension.onGeneric :
    Realization (U:=γ ⁻¹ᵁ C₁.U) (O:=γ ⁻¹ᵁ B.σ.ker.support.compl)
      P₀.generic (C₁.fibreEntry γ (γ.app C₁.overlap P₀.c)) :=
  framedPull C₁.sub C₁.quotient γ P₀.realization C₁.covers

theorem LiftedExtension.finite_both :
    P₀.special.E.IsFinitePresentation ∧ P₀.generic.E.IsFinitePresentation := by
  have := P₀.finite
  exact ⟨isFinitePresentation_pullback B.i P₀.row.E,isFinitePresentation_pullback γ P₀.row.E⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
