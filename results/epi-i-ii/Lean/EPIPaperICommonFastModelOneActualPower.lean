import EPIPaperICommonFastModelExtensionDeterminant
import EPIPaperICommonOverlapGenericSymmetricPower
import EPIPaperICommonAddPointOneDegeneration
import EPIPaperICommonUnpointedAtClass

/-! I, §7.5. A coherent model of the twisted power on the original family, with its ordered generic basis, reducing the degeneration to the special fibre. -/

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
/-! I, §7.5. The actual finite-presentation column sheaves on the marked family and both induced bases. -/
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
open EPI.FastChain.Overlap (columns columnFrame columns_finite PowerCharts byColumns
  byColumns_finite columnCharts compare_powers)
open EPI.FastChain.LineCover (RelativeFrame binaryFrame)
open EPI.NativeSymmetricLineSheaf (symPow)
open MonoidalCategory
variable (d₀ : ℕ)

abbrev ExtensionCover.frames (C₁ : ExtensionCover F H J r₀) (d₀ : ℕ) :=
  columnFrame C₁.sub C₁.quotient C₁.scalar d₀

/-- A coherent model for the twisted power. The far presentation is
a sum of corrected columns, also on the neighbourhoods of both nodes. -/
abbrev LiftedExtension.power := byColumns (O:=B.σ.ker.support.compl) (C₁.frames d₀) P₀.c

abbrev LiftedExtension.powerCharts :
    PowerCharts (O:=B.σ.ker.support.compl) (P₀.power d₀) (C₁.frames d₀) P₀.c :=
  columnCharts _ _

theorem LiftedExtension.coherent : (P₀.power d₀).IsFinitePresentation := by
  have := B.proper
  have : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian π
  have : (F.obj r₀).IsFinitePresentation := B.aux_finite _ _
  have := H.finite
  have := J.finite
  have := finite_dual (F.obj r₀)
  have := finite_product (F.obj r₀) H.obj
  have : ∀ i, (columns (dualOf (F.obj r₀)) (product (F.obj r₀) H.obj) J.obj d₀ i).IsFinitePresentation :=
    columns_finite d₀
  exact byColumns_finite _ _ C₁.covers

def LiftedExtension.bases : RelativeFrame γ B.i (P₀.power d₀) C₁.U d₀ :=
  (P₀.powerCharts d₀).relative γ B.i C₁.affine C₁.affine_both.2 C₁.affine_both.1
end

section
/-! I, §7.5. On the original generic curve obtain the twisted symmetric power and the ordered adapted frame. -/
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
open EPI.FastChain.Overlap (columns columnFrame columns_finite PowerCharts byColumns
  byColumns_finite columnCharts compare_powers)
open EPI.FastChain.LineCover (RelativeFrame binaryFrame)
open EPI.NativeSymmetricLineSheaf (symPow)
open MonoidalCategory
variable (d₀ : ℕ)
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)

def TotalLine.actual (J : TotalLine B G e₀ f₀ C₀ m T₀) : InvertibleSheaf Y :=
  ⟨(Scheme.Modules.pullback γ).obj J.obj,(isInvertible Y).prop_of_iso J.generic.symm T₀.property⟩

def TotalLine.onCurve (J : TotalLine B G e₀ f₀ C₀ m T₀) :
    (lineOn B.n₀ J.actual).obj ≅ (lineOn B.n₀ T₀).obj :=
  (Scheme.Modules.pullback B.n₀).mapIso J.generic

theorem LiftedExtension.generic_quasi : P₀.generic.E.IsQuasicoherent := by
  have := P₀.finite_both.2
  infer_instance

attribute [local instance] LiftedExtension.generic_quasi

/-- The actual generic fibre is the required twisted power, in a basis
adapted to the lifted subline. This is the equality of ordered bases
used before imposing the jet conditions. -/
theorem LiftedExtension.comparison :
    ∃ (l : LineFrame (F.subline r₀).obj (γ ⁻¹ᵁ C₁.U))
      (v : Pair P₀.generic.E (γ ⁻¹ᵁ C₁.U)) (l₁ : LineFrame J.actual.obj (γ ⁻¹ᵁ C₁.U))
      (η : (Scheme.Modules.pullback γ).obj (P₀.power d₀) ≅ symPow P₀.generic.E d₀ ⊗ J.actual.obj),
      Adapted P₀.generic.i P₀.generic.p l v ∧
        (P₀.bases d₀).generic = binaryFrame (P₀.bases d₀).gen v l₁ η := by
  have := fraction_immersion (q:=q)
  have : ((Scheme.Modules.pullback γ).obj (dualOf (F.obj r₀))).IsQuasicoherent :=
    InvertibleSheaf.isQuasicoherent_obj (F.subline r₀)
  have : ((Scheme.Modules.pullback γ).obj (product (F.obj r₀) H.obj)).IsQuasicoherent :=
    InvertibleSheaf.isQuasicoherent_obj (F.quotientLine H r₀)
  exact compare_powers (F.subline r₀).property (F.quotientLine H r₀).property
    J.actual.property P₀.onGeneric ((P₀.powerCharts d₀).pull γ) C₁.covers C₁.affine_both.2
end

section
/-! I, §7.5. The full degeneration from a marked closed-fibre comparison on this very model. -/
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
open EPI.FastChain.Overlap (columns columnFrame columns_finite PowerCharts byColumns
  byColumns_finite columnCharts compare_powers)
open EPI.FastChain.LineCover (RelativeFrame binaryFrame)
open EPI.NativeSymmetricLineSheaf (symPow)
open MonoidalCategory
variable (d₀ : ℕ)
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)
open EPI.FastChain.FirstRank (Marked)
open EPI.FastChain.SecondRank (OverField)
open EPI.FastChain.AddPoint (Degeneration)
open EPI.FastChain.Pole (Branches)
attribute [local instance] LiftedExtension.generic_quasi

theorem ExtensionCover.smooth_chart (C₁ : ExtensionCover F H J r₀) :
    SmoothOfRelativeDimension 1 (C₁.U.ι ≫ π) := by
  have := B.smooth
  exact EPI.FastChain.AddPoint.smooth_on (homOfLE C₁.smooth) π

/-- The remaining datum lives entirely on the special fibre. The scalar
field structure here is the one induced by the actual projection. -/
def LiftedExtension.specialModel (z : Fin 3 → K) (H₀ : Branches) (E : ℤ) : Prop :=
  let _ : Z.Over (SpecOf K) := ⟨b⟩
  ∃ L : EPI.FastChain.FirstRank.Marked (P₀.bases d₀).closed (P₀.bases d₀).sp
    (B.σ.ker.comap B.i) z H₀ E, OverField L

set_option maxRecDepth 6400 in
theorem LiftedExtension.degeneration {z : Fin 3 → K} {H₀ : Branches} {E : ℤ}
    {D₀ : Div} (hm : (lineOn B.n₀ M).obj ≅ (conormalBundle A.C.cartier).obj)
    (ht : (lineOn B.n₀ T₀).obj ≅ (A.fastOn D₀).obj) (s : P₀.specialModel d₀ z H₀ E) :
    Degeneration (Geometric K) (conormalBundle A.C.cartier) A.markAtThree
      (A.fastOn D₀) z d₀ H₀ E := by
  let _ : Z.Over (SpecOf K) := ⟨b⟩
  let _ : R.Over (SpecOf (PowerSeries K)) := ⟨π⟩
  let _ : Y.Over (SpecOf (Laurent K)) := ⟨α⟩
  let _ : Algebra (Laurent K) (Geometric K) := B.embedding.toAlgebra
  have : IsIntegral Z := u.D.integral
  have : IsProper (R ↘ SpecOf (PowerSeries K)) := B.proper
  have : SmoothOfRelativeDimension 1 (C₁.U.ι ≫ (R ↘ SpecOf (PowerSeries K))) := C₁.smooth_chart
  have := P₀.coherent d₀
  obtain ⟨l,v,t,η,ad,k⟩ := P₀.comparison d₀
  obtain ⟨Z₀,g⟩ := s
  exact Degeneration.data (X:=R) (Y:=Y) (C:=Z) (U:=C₁.U) (V:=P₀.power d₀)
    (L:=Laurent K) (D':=F.subline r₀) (N:=F.quotientLine H r₀) (M':=M) (l₀:=l)
    B.charts.fibre q B.base C₁.contains B.n₀ B.geometric P₀.generic
    (P₀.bases d₀) Z₀ g (F.determinant H r₀) J.actual v ad t η k hm
    (J.onCurve ≪≫ ht) B.mark
end

section
/-! I, §7.5. Use the same ordinary coordinate and the actual two generic line bundles for the unpointed upper bounds. -/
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
open EPI.FastChain.Overlap (columns columnFrame columns_finite PowerCharts byColumns
  byColumns_finite columnCharts compare_powers)
open EPI.FastChain.LineCover (RelativeFrame binaryFrame)
open EPI.NativeSymmetricLineSheaf (symPow)
open MonoidalCategory
variable (d₀ : ℕ)
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)
open EPI.FastChain.FirstRank (Marked)
open EPI.FastChain.SecondRank (OverField)
open EPI.FastChain.AddPoint (Degeneration)
open EPI.FastChain.Pole (Branches)
attribute [local instance] LiftedExtension.generic_quasi

theorem LiftedExtension.degenerates {z : Fin 3 → K} {H₀ : Branches}
    {D₀ : Div} (hz : Function.Injective z) (nz : ∀ i, z i ≠ 0)
    (hm : (lineOn B.n₀ M).obj ≅ (conormalBundle A.C.cartier).obj)
    (ht : (lineOn B.n₀ T₀).obj ≅ (A.fastOn D₀).obj)
    (s : P₀.specialModel d₀ z H₀ (pair D₀ Cusp.fast)) :
    A.degenerates D₀ d₀ H₀ :=
  ⟨K, inferInstance, inferInstance, z, hz, nz, P₀.degeneration d₀ hm ht s⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
