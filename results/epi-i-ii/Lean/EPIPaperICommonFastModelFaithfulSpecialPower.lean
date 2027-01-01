import EPIPaperICommonCoarsePowersAtNodes
import EPIPaperICommonFastModelOneActualPower
import EPIPaperICommonCoordinateFourEnds

/-! I, §7.5. Both completed nodes, dense detection and regularity of the parameter on the actual corrected power. What remains of the marked comparison. -/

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
/-! I, §7.5. Both nodes are on the same affine complement. They accept the chosen completed coordinates on the corrected columns. -/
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
open Reciprocal
open EPI.FastChain.Overlap (pulled components pullMany)
open EPI.FastChain.FirstRank (CompletedNode FourEnds)

theorem Ramified.off_ordinary {B : Ramified s₀ D q} {p₀ : Z} (z : p₀ ∉ u.D.O) :
    B.i p₀ ∈ B.σ.ker.support.compl :=
  (show B.i p₀ ∈ B.U ⊔ B.σ.ker.support.compl by rw [B.cover B.marked]; trivial).resolve_left
    (fun v => z (B.inside v))

theorem Ramified.nodes (B : Ramified s₀ D q) :
    B.i (longPoint u.D) ∈ B.σ.ker.support.compl ∧
      B.i (shortPoint u.D) ∈ B.σ.ker.support.compl :=
  ⟨Ramified.off_ordinary (fun z => ((u.D.mem _).mp z).1 rfl),
   Ramified.off_ordinary (fun z => ((u.D.mem _).mp z).2 rfl)⟩

theorem LiftedExtension.accepts_both [IsLocallyNoetherian Z] :
    AcceptsCharts B.i u.coord.longPair B.charts.long e₀ (P₀.powerCharts d₀).far ∧
    AcceptsCharts B.i u.coord.shortPair B.charts.short f₀ (P₀.powerCharts d₀).far := by
  have := B.proper
  have : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian π
  have : (F.obj r₀).IsFinitePresentation := B.aux_finite _ _
  have := H.finite
  have := J.finite
  have := finite_dual (F.obj r₀)
  have := finite_product (F.obj r₀) H.obj
  have : ∀ i, (columns (dualOf (F.obj r₀)) (product (F.obj r₀) H.obj) J.obj d₀ i).IsFinitePresentation :=
    columns_finite d₀
  have := P₀.coherent d₀
  exact ⟨accepts _ _ _ _ _ B.charts.fibre B.nodes.1 B.punctured_affine,
    accepts _ _ _ _ _ B.charts.fibre B.nodes.2 B.punctured_affine⟩
end

section
/-! I, §7.5. The actual marked power has faithful completed nodes of the two required indices. -/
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
open Reciprocal
open EPI.FastChain.Overlap (pulled components pullMany)
open EPI.FastChain.FirstRank (CompletedNode FourEnds)

abbrev LiftedExtension.specialPower := (Scheme.Modules.pullback B.i).obj (P₀.power d₀)

/-- Two faithful completed charts of the actual special fibre of the
twisted power, using the two indices after the very same base change. -/
theorem LiftedExtension.completed [IsLocallyNoetherian Z] :
    ∃ (c : CompletedNode K (P₀.specialPower d₀) (longPoint u.D) d₀)
      (d : CompletedNode K (P₀.specialPower d₀) (shortPoint u.D) d₀),
      c.e = u.coord.longPair.equiv ∧ d.e = u.coord.shortPair.equiv ∧
      c.s.m = 16*n ∧ d.s.m = 6*n := by
  have := B.proper
  have : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian π
  have : (F.obj r₀).IsFinitePresentation := B.aux_finite _ _
  have := H.finite
  have := J.finite
  have := finite_dual (F.obj r₀)
  have := finite_product (F.obj r₀) H.obj
  obtain ⟨l,r⟩ := P₀.accepts_both d₀
  obtain ⟨⟨x⟩,⟨y⟩⟩ := F.charts r₀
  obtain ⟨z⟩ := l _ (powerColumn _ _ (dualChart _ _ x) (productChart _ _ x H.long) J.long d₀)
  obtain ⟨w⟩ := r _ (powerColumn _ _ (dualChart _ _ y) (productChart _ _ y H.short) J.short d₀)
  exact ⟨z.node,w.node,z.axes,w.axes,z.index,w.index⟩
end

section
/-! I, §7.5. Local freeness of the corrected special power away from the two nodes. -/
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
open Reciprocal
open EPI.FastChain.Overlap (pulled components pullMany)
open EPI.FastChain.FirstRank (CompletedNode FourEnds)
open EPI.FastChain.Overlap (colBasis pulledFrames)
open EPI.FastChain.LineCover (Frame)
open EPI.FastChain.Specialization (DenseDetection dense_at_nodes)
open EPI.FastChain.FirstRank (framed_stalk)

theorem LiftedExtension.ordinary_basis (t : u.D.O ≤ B.i ⁻¹ᵁ G.ordinary w)
    {z : Z} (hz : z ∈ u.D.O) :
    ∃ U : Z.Opens, IsAffineOpen U ∧ z ∈ U ∧
      Nonempty (Frame (P₀.specialPower d₀) U (Fin (d₀+1))) := by
  by_cases r : B.i z ∈ C₁.U
  · exact ⟨B.i ⁻¹ᵁ C₁.U,C₁.affine_both.1,r,⟨(P₀.bases d₀).closed⟩⟩
  have n : B.i z ∈ B.σ.ker.support.compl :=
    (show B.i z ∈ C₁.U ⊔ B.σ.ker.support.compl by rw [C₁.covers]; trivial).resolve_left r
  have := B.proper
  have : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian π
  have : (F.obj r₀).IsFinitePresentation := B.aux_finite _ _
  let D₁ := G.ordinary w ⊓ (F.I*F.J).support.compl
  have m : B.i z ∈ D₁ := ⟨t hz,F.ordinary hz⟩
  obtain ⟨e,d⟩ := F.common G D₁ inf_le_left inf_le_right r₀ H.signed
  obtain ⟨O,h,_,⟨l⟩,⟨a⟩,⟨g⟩⟩ :=
    frames_for_extension e d (F.common G D₁ inf_le_left inf_le_right r₀ J.signed).2 m
  obtain ⟨U,u,i,j⟩ := exists_isAffineOpen_mem_and_subset
    (show B.i z ∈ O ⊓ B.σ.ker.support.compl from ⟨h,n⟩)
  let v := homOfLE (j.trans inf_le_left)
  let y := columnFrame (l.restrict v) (a.restrict v) (g.restrict v) d₀
  exact ⟨B.i ⁻¹ᵁ U,u.preimage B.i,i,⟨colBasis ((P₀.powerCharts d₀).pull B.i).far
    (B.i.preimage_mono (j.trans inf_le_right)) (pulledFrames B.i y)⟩⟩
end

section
/-! I, §7.5. Dense detection from the completed actual nodes and ordinary local frames. -/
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
open Reciprocal
open EPI.FastChain.Overlap (pulled components pullMany)
open EPI.FastChain.FirstRank (CompletedNode FourEnds)
open EPI.FastChain.Overlap (colBasis pulledFrames)
open EPI.FastChain.LineCover (Frame)
open EPI.FastChain.Specialization (DenseDetection dense_at_nodes)
open EPI.FastChain.FirstRank (framed_stalk)

/-- No section of the actual corrected special power is lost on
a nonempty open. The comparison to the interpolation frame is not
needed for this assertion. -/
theorem LiftedExtension.detect [IsLocallyNoetherian Z]
    (t : u.D.O ≤ B.i ⁻¹ᵁ G.ordinary w) {V₁ : Z.Opens} (h : Nonempty V₁) :
    DenseDetection (P₀.specialPower d₀) V₁ := by
  have := u.D.integral
  have := P₀.coherent d₀
  have : (P₀.specialPower d₀).IsFinitePresentation := by
    unfold specialPower
    infer_instance
  obtain ⟨l,r,_,_,_,_⟩ := P₀.completed d₀
  let x := longPoint u.D
  let y := shortPoint u.D
  apply dense_at_nodes (K:=K) (D:={x,y}) (Set.finite_singleton y |>.insert x) _ _ _ h
  · intro z hz
    rcases (show z = x ∨ z = y from hz) with rfl | rfl
    · exact point_closed (b:=b) (p:=u.D.q 0 ≫ u.D.ν) (by rw [Category.assoc,u.D.base,u.D.rational])
    exact point_closed (b:=b) (p:=u.D.q 2 ≫ u.D.ν) (by rw [Category.assoc,u.D.base,u.D.rational])
  · intro z hz
    rcases (show z = x ∨ z = y from hz) with rfl | rfl
    · exact l.node
    exact r.node
  intro z hz
  obtain ⟨U,h,z₀,⟨a⟩⟩ := P₀.ordinary_basis d₀ t
    ((u.D.mem z).mpr ⟨fun e => hz (Or.inl e),fun e => hz (Or.inr e)⟩)
  exact framed_stalk h a ⟨z,z₀⟩
end

section
/-! I, §7.5. All the corrected powers have regular parameter on the actual family. -/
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
open Reciprocal
open EPI.FastChain.Overlap (pulled components pullMany)
open EPI.FastChain.FirstRank (CompletedNode FourEnds)
open EPI.FastChain.Overlap (colBasis pulledFrames)
open EPI.FastChain.LineCover (Frame)
open EPI.FastChain.Specialization (DenseDetection dense_at_nodes)
open EPI.FastChain.FirstRank (framed_stalk)
open EPI.FastChain.Specialization (regular_from_special)

theorem ExtensionCover.center (C₁ : ExtensionCover F H J r₀) :
    u.D.ν (x.specialPoint (closedPoint K)) ∈ B.i ⁻¹ᵁ C₁.U := by
  have := B.proper
  have := B.σ.isClosedImmersion_of_comp_eq_id B.base
  have h : u.D.ν (x.specialPoint (closedPoint K)) ∈ ((B.σ.ker.comap B.i).support : Set Z) := by
    rw [B.point,Scheme.Hom.support_ker]
    exact subset_closure ⟨closedPoint K,rfl⟩
  rw [support_comap] at h
  change B.i (u.D.ν (x.specialPoint (closedPoint K))) ∈ (B.σ.ker.support : Set R) at h
  rw [Scheme.Hom.support_ker,B.σ.isClosedEmbedding.isClosed_range.closure_eq] at h
  obtain ⟨z,e⟩ := h
  change B.i (u.D.ν (x.specialPoint (closedPoint K))) ∈ C₁.U
  exact e ▸ (show B.σ z ∈ C₁.U from C₁.contains trivial)

abbrev ExtensionCover.toOrdinary (C₁ : ExtensionCover F H J r₀) :
    B.i ⁻¹ᵁ C₁.U ⟶ u.D.O :=
  homOfLE ((B.i.preimage_mono C₁.smooth).trans B.inside)

/-- The parameter is regular on the corrected power. This is already
true before the interpolation and jet comparison. -/
theorem LiftedExtension.parameter_mono [IsLocallyNoetherian Z]
    (h : u.D.O ≤ B.i ⁻¹ᵁ G.ordinary w) :
    let _ : R.Over (SpecOf (PowerSeries K)) := ⟨π⟩
    Mono ((P₀.power d₀).globalSectionsSmul
      (baseRingToGlobalSections (PowerSeries K) R PowerSeries.X)) := by
  let _ : Z.Over (SpecOf K) := ⟨b⟩
  let _ : R.Over (SpecOf (PowerSeries K)) := ⟨π⟩
  have : IsProper (R ↘ SpecOf (PowerSeries K)) := B.proper
  have : SmoothOfRelativeDimension 1 (C₁.U.ι ≫ (R ↘ SpecOf (PowerSeries K))) := C₁.smooth_chart
  have := P₀.coherent d₀
  exact regular_from_special B.charts.fibre C₁.affine (P₀.bases d₀).frame
    (P₀.detect d₀ h (V₁:=B.i ⁻¹ᵁ C₁.U) ⟨⟨_,C₁.center⟩⟩)
end

section
/-! I, §7.5. Recover the actual marked datum and the ground-field structure from the four expansions and the prescribed jet. -/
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
open Reciprocal
open EPI.FastChain.Overlap (pulled components pullMany)
open EPI.FastChain.FirstRank (CompletedNode FourEnds)
open EPI.FastChain.Overlap (colBasis pulledFrames)
open EPI.FastChain.LineCover (Frame)
open EPI.FastChain.Specialization (DenseDetection dense_at_nodes)
open EPI.FastChain.FirstRank (framed_stalk)
open EPI.FastChain.Specialization (regular_from_special)
open EPI.FastChain.FirstRank (reframe)

theorem LiftedExtension.from_ends {H₀ : Branches} {E : ℤ}
    (f₀ : Frame (P₀.specialPower d₀) u.D.O (Fin (d₀+1)))
    (c : FourEnds f₀ u.coord.α H₀ E)
    {B₀ : ModuleCat.{u} Γ(Z,B.i ⁻¹ᵁ C₁.U)} (P Q : Module.Basis Bool Γ(Z,B.i ⁻¹ᵁ C₁.U) B₀)
    (v : ∀ j, shrink (P₀.specialPower d₀) C₁.toOrdinary (f₀ j) =
      reframe (P₀.bases d₀).closed P Q j)
    (hP : Q.repr (P true - P false) true ∈
      ((x.specialPoint ≫ u.D.ν).ker.ideal ⟨_,C₁.affine_both.1⟩)^3) :
    P₀.specialModel d₀ u.coord.z H₀ E := by
  let _ : Z.Over (SpecOf K) := ⟨b⟩
  have : IsSeparated (Z ↘ SpecOf K) := ‹IsSeparated b›
  have z := marked_test x y u.coord u.mark (P₀.bases d₀).sp C₁.toOrdinary
    (P₀.bases d₀).closed f₀ c P Q v hP
  have k : B.σ.ker.comap B.i = (x.section₀ ≫ y.c).ker.comap k :=
    B.point.trans u.mark
  unfold specialModel
  rw [k]
  exact z
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
