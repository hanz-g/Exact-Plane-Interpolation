import EPIPaperICommonFastModelAuxiliaryPivots
import EPIPaperICommonOverlapExactGeneratorsOnBothCharts
import EPIPaperICommonCoarseCoordinateOnTheTwoOpens

/-! I, §7.5. Lift one actual extension for all symmetric powers. The two chain tests now imply the original degeneration for the prescribed lines. -/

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
/-! I, §7.5. A point on the actual special fibre lies above the closed mark. Specify the exact lifts of its generators. -/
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
open EPI.FastChain.Plumbing (actual_cut)
open EPI.FastChain.Coarse
open EPI.FastChain.Overlap (OnFibre ArcOrder arcs arcs_first arcs_last ordinary_frame)
variable (e₀ : IsPrimitiveRoot ξ (16*n)) (f₀ : IsPrimitiveRoot η (6*n))
variable (G : Graphs s₀)
open EPI.FastChain (inner LongModel ShortModel)
open Cusp (fast)
variable {D₀ : Div} {z μ' : ℤ} {lam σ₀ : ℚ}
    (L : LongModel n ((oldClass D₀).2 ∘ Slots.positions) z lam)
    (S : ShortModel n ((oldClass D₀).2 ∘ Slots.positions) μ' σ₀)
variable {B e₀ f₀ G L S}
    (P₀ : OrderedLines (D₀:=D₀) B e₀ f₀ G L S) (F : Auxiliary B e₀ f₀ L S)
variable {P₀ F} {r₀ : ℕ} (C : OrderedCover P₀ F r₀)
open EPI.FastChain.Overlap (columns)
open EPI.FastChain.Overlap (pulledFrames)
open IsLocalRing

theorem Ramified.special_origin (B : Ramified s₀ D q) :
    ∃ z : Z, B.i z = B.σ (closedPoint (PowerSeries K)) := by
  have t : (origin K ≫ B.σ) ≫ π = 𝟙 _ ≫ origin K := by
    rw [Category.assoc,B.base,Category.id_comp,Category.comp_id]
  let z := B.charts.fibre.lift _ _ t
  have d : z ≫ B.i = origin K ≫ B.σ := B.charts.fibre.lift_fst _ _ t
  exact ⟨z (closedPoint K),(congrArg (fun k : SpecOf K ⟶ R => k (closedPoint K)) d).trans
    (congrArg B.σ (EPI.FastChain.LineCover.origin_closed K))⟩

def OrderedCover.matches : Prop :=
  ∀ (N : ℕ) (i : Fin (N+1)), pulledFrames B.i (C.C.frames N) i =
    (C.basis N i).gen₀.restrict C.C.toOrdinary
end

section
/-! I, §7.5. The three exact lifts can be used on one affine open still containing the whole marked trait. -/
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
open EPI.FastChain.Plumbing (actual_cut)
open EPI.FastChain.Coarse
open EPI.FastChain.Overlap (OnFibre ArcOrder arcs arcs_first arcs_last ordinary_frame)
variable (e₀ : IsPrimitiveRoot ξ (16*n)) (f₀ : IsPrimitiveRoot η (6*n))
variable (G : Graphs s₀)
open EPI.FastChain (inner LongModel ShortModel)
open Cusp (fast)
variable {D₀ : Div} {z μ' : ℤ} {lam σ₀ : ℚ}
    (L : LongModel n ((oldClass D₀).2 ∘ Slots.positions) z lam)
    (S : ShortModel n ((oldClass D₀).2 ∘ Slots.positions) μ' σ₀)
variable {B e₀ f₀ G L S}
    (P₀ : OrderedLines (D₀:=D₀) B e₀ f₀ G L S) (F : Auxiliary B e₀ f₀ L S)
variable {P₀ F} {r₀ : ℕ} (C : OrderedCover P₀ F r₀)
open EPI.FastChain.Overlap (columns)
open EPI.FastChain.Overlap (pulledFrames)
open IsLocalRing

include C in
theorem OrderedCover.refine_frames : ∃ W : OrderedCover P₀ F r₀, W.matches := by
  obtain ⟨z,hz⟩ := B.special_origin
  have a : B.i z ∈ C.C.U := hz.symm ▸
    (show B.σ (closedPoint (PowerSeries K)) ∈ C.C.U from C.C.contains trivial)
  have d : z ∈ u.D.O := C.C.toOrdinary.le a
  obtain ⟨O,h,w⟩ := C.gen.dual.three (C.gen.prod P₀.m) P₀.t d
  have y : B.σ (closedPoint (PowerSeries K)) ∈ C.C.U ⊓ O := hz ▸
    (show B.i z ∈ C.C.U ⊓ O from ⟨a,h⟩)
  obtain ⟨V,v,t,j,c,_⟩ := B.inside_affine y
  have u₀ := v.trans inf_le_left
  have k := (B.i.preimage_mono u₀).trans C.C.toOrdinary.le
  obtain ⟨m,n,r,q⟩ := w V (v.trans inf_le_right) k
  let E : ExtensionCover F P₀.H P₀.J r₀ :=
    ⟨V,u₀.trans C.C.smooth,u₀.trans C.C.graphs,u₀.trans C.C.auxiliary,t,j,c,m,n,r⟩
  exact ⟨⟨E,C.gen,C.long,C.short,C.big,C.small⟩,q⟩
end

section
/-! I, §7.5. Read off the four tests from a single ordinary matrix. The last order records the full marked shift. -/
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
open EPI.FastChain.Plumbing (actual_cut)
open EPI.FastChain.Coarse
open EPI.FastChain.Overlap (OnFibre ArcOrder arcs arcs_first arcs_last ordinary_frame)
variable (e₀ : IsPrimitiveRoot ξ (16*n)) (f₀ : IsPrimitiveRoot η (6*n))
variable (G : Graphs s₀)
open EPI.FastChain (inner LongModel ShortModel)
open Cusp (fast)
variable {D₀ : Div} {z μ' : ℤ} {lam σ₀ : ℚ}
    (L : LongModel n ((oldClass D₀).2 ∘ Slots.positions) z lam)
    (S : ShortModel n ((oldClass D₀).2 ∘ Slots.positions) μ' σ₀)
variable {B e₀ f₀ G L S}
    (P₀ : OrderedLines (D₀:=D₀) B e₀ f₀ G L S) (F : Auxiliary B e₀ f₀ L S)
variable {P₀ F} {r₀ : ℕ} (C : OrderedCover P₀ F r₀)
open EPI.FastChain.Overlap (columns)
variable {t₀ : Γ(Z,B.i ⁻¹ᵁ C.C.overlap)} (P : LiftedExtension C.C t₀)
open EPI.FastChain.LineCover (Frame)
open EPI.FastChain.Pole (paired reverseMap)
open EPI.FastChain (inner_succ UnitTwist)
open EPI.FastChain.FirstRank (FourEnds)
variable {C} {N : ℕ} {G₀ : Frame (P.specialPower N) u.D.O (Fin (N+1))}
variable {N₀ : ℕ}
  {Q : PivotPolys u.coord.z F.shifts.uFin F.shifts.vFin N₀ (F.shifts.precision r₀)}

theorem marked_shift (a : ℤ) (m j r : ℕ) :
    a - (subOrders m j 0).2 + (m:ℤ)*r = a - (subOrders m j r).2 := by
  simp [subOrders]
  abel

theorem OrderedCover.all_changes (fit : F.shifts.Fits r₀ N₀)
    (w : WrittenFar u.coord.toChart Q (C.basis N) (P.powerCharts N).far G₀) :
    OrderedCover.changes P G₀ := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · exact WrittenFar.finite_at (f:=F.shifts) (r:=r₀) w 0 rfl rfl rfl
  · refine WrittenFar.finite_at (f:=F.shifts) (r:=r₀) w 1 rfl rfl ?_
    simp only [Prod.snd_sub,Prod.snd_add,add_comm]
  · exact WrittenFar.finite_at (f:=F.shifts) (r:=r₀) w 2 rfl rfl rfl
  · refine WrittenFar.last_at (f:=F.shifts) (r:=r₀) w fit ?_ ?_ ?_
    · exact marked_shift _ (6*n) F.short r₀
    · exact marked_shift _ (6*n) F.short r₀
    simp only [Prod.snd_sub,Prod.snd_add,add_comm]
end

section
/-! I, §7.5. The explicit coefficient gives a comparison on the actual closed fibre at every symmetric degree. -/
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
open EPI.FastChain.Plumbing (actual_cut)
open EPI.FastChain.Coarse
open EPI.FastChain.Overlap (OnFibre ArcOrder arcs arcs_first arcs_last ordinary_frame)
variable (e₀ : IsPrimitiveRoot ξ (16*n)) (f₀ : IsPrimitiveRoot η (6*n))
variable (G : Graphs s₀)
open EPI.FastChain (inner LongModel ShortModel)
open Cusp (fast)
variable {D₀ : Div} {z μ' : ℤ} {lam σ₀ : ℚ}
    (L : LongModel n ((oldClass D₀).2 ∘ Slots.positions) z lam)
    (S : ShortModel n ((oldClass D₀).2 ∘ Slots.positions) μ' σ₀)
variable {B e₀ f₀ G L S}
    (P₀ : OrderedLines (D₀:=D₀) B e₀ f₀ G L S) (F : Auxiliary B e₀ f₀ L S)
variable {P₀ F} {r₀ : ℕ} (C : OrderedCover P₀ F r₀)
open EPI.FastChain.Overlap (columns)
variable {t₀ : Γ(Z,B.i ⁻¹ᵁ C.C.overlap)} (P : LiftedExtension C.C t₀)
open EPI.FastChain.LineCover (Frame)
open EPI.FastChain.Pole (paired reverseMap)
open EPI.FastChain (inner_succ UnitTwist)
open EPI.FastChain.FirstRank (FourEnds)
variable {C} {N : ℕ} {G₀ : Frame (P.specialPower N) u.D.O (Fin (N+1))}
variable {N₀ : ℕ}
  {Q : PivotPolys u.coord.z F.shifts.uFin F.shifts.vFin N₀ (F.shifts.precision r₀)}

abbrev OrderedCover.shear (C : OrderedCover P₀ F r₀)
    (Q : PivotPolys u.coord.z F.shifts.uFin F.shifts.vFin N₀ (F.shifts.precision r₀)) :
    Γ(Z,B.i ⁻¹ᵁ C.C.overlap) :=
  shearCoefficient (A:=u.coord.toChart) Q C.C.toOrdinary.le
    (parameter_off_mark u.coord.toChart B.point)

theorem OrderedCover.compare (N : ℕ) (fit : F.shifts.Fits r₀ N₀)
    (h : C.matches) (v : t₀ = C.shear Q) :
    Nonempty (OrderedCover.Comparison P N) := by
  have e := parameter_off_mark u.coord.toChart B.point
  obtain ⟨g,j,w⟩ := compare_on_fibre (A:=u.coord.toChart) Q (P.powerCharts N) (C.basis N)
    C.C.toOrdinary.le e C.C.covers (h N) (P.reduces.trans v)
  let c := parameterOn u.coord.toChart C.C.toOrdinary.le
  refine ⟨⟨g,OrderedCover.all_changes P fit w,
    ModuleCat.of Γ(Z,B.i ⁻¹ᵁ C.C.U) (Bool → Γ(Z,B.i ⁻¹ᵁ C.C.U)),
    std _,pairAt (A:=u.coord.toChart) Q C.C.toOrdinary.le,j,?_⟩⟩
  exact Q.third_ideal c _ (parameter_at_mark u.coord.toChart C.C.toOrdinary.le C.C.affine_both.1)
end

section
/-! I, §7.5. Construct the degeneration for the given lines from the chain tests, choosing one lift for every symmetric degree. -/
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
open EPI.FastChain.Plumbing (actual_cut)
open EPI.FastChain.Coarse
open EPI.FastChain.Overlap (OnFibre ArcOrder arcs arcs_first arcs_last ordinary_frame)
variable (e₀ : IsPrimitiveRoot ξ (16*n)) (f₀ : IsPrimitiveRoot η (6*n))
variable (G : Graphs s₀)
open EPI.FastChain (inner LongModel ShortModel)
open Cusp (fast)
variable {D₀ : Div} {z μ' : ℤ} {lam σ₀ : ℚ}
    (L : LongModel n ((oldClass D₀).2 ∘ Slots.positions) z lam)
    (S : ShortModel n ((oldClass D₀).2 ∘ Slots.positions) μ' σ₀)
variable {B e₀ f₀ G L S}
    (P₀ : OrderedLines (D₀:=D₀) B e₀ f₀ G L S) (F : Auxiliary B e₀ f₀ L S)
open EPI.FastChain.Pole (paired)
open EPI.FastChain (UnitTwist)
variable {N : ℕ}

/-- Choose the common pole before the symmetric degree. The same
extension works for every degree satisfying the two chain tests. -/
theorem OrderedLines.extension (H : ℕ) :
    ∃ r : ℕ, H ≤ r ∧ ∃ (C : OrderedCover P₀ F r) (t : Γ(Z,B.i ⁻¹ᵁ C.C.overlap))
      (P : LiftedExtension C.C t), ∀ N, Nonempty (OrderedCover.Comparison P N) := by
  obtain ⟨r,d,h,q⟩ := F.shifts.fit H
  obtain ⟨Q⟩ := choose_pivots u.coord.nonzero u.coord.different q.1 F.shifts.uFin
    F.shifts.vFin (F.shifts.precision r)
  obtain ⟨C⟩ := P₀.cover F r
  obtain ⟨C',m⟩ := C.refine_frames
  obtain ⟨P⟩ := C'.C.lift (C'.shear Q)
  exact ⟨r,h,C',_,P,fun N => OrderedCover.compare P N q m rfl⟩

include P₀ in
theorem OrderedLines.degenerates
    (wl : ∀ j : Fin (N+1), ∃ a b, UnitTwist (inner 15 n) (L.degree N j.val) a b)
    (ws : ∀ j : Fin (N+1), ∃ a b, UnitTwist (inner 5 n) (S.degree N j.val) a b) :
    A.degenerates D₀ N (paired N (inner 15 n) (inner 5 n) (L.degree N) (S.degree N)) := by
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian k
  obtain ⟨F⟩ := choose_auxiliary B e₀ f₀ L S
  obtain ⟨_,_,_,_,P,q⟩ := P₀.extension F 0
  exact OrderedCover.Comparison.degenerates P (q N).some wl ws
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
