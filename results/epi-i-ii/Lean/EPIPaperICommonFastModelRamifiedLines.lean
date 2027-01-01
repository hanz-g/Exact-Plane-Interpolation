import EPIPaperICommonFastModelGraphFactors
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension

/-! I, §7.2. Pull the twenty graph ideals to the same ramified surface. Identify them at both nodes and recover the scalar, determinant and marking on the geometric fibre. -/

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
/-! I, §7.2. Recover the same horizontal ideals on the original geometric fibre. -/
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
variable (G : Graphs s₀)
open Reciprocal

/-- The ideal of the image of an original horizontal divisor on the
single ramified coarse family. -/
def Graphs.ideal (w : R ⟶ y.target) (s : Slot) : R.IdealSheafData :=
  (G.sec s ≫ y.c).ker.comap w

theorem Graphs.image_section (s : Slot) :
    (G.sec s ≫ y.c) ≫ y.base = 𝟙 _ := by
  rw [Category.assoc,y.over,G.sec_base]

theorem Graphs.original_ideal (s : Slot) :
    (G.sec s ≫ y.c).ker.comap (x.q ≫ y.c) = (G.sec s).ker.comap x.q := by
  have := x.smoothing.family.proper
  have := y.proper
  have p := (x.coarse y).2.2.2.2.1
  obtain ⟨i,t,v,z⟩ := pullback_mark x.q x.sq _ (G.sec_base s)
  obtain ⟨j,r,k,l⟩ := pullback_mark _ p _ (G.image_section s)
  have a : i = j := by
    apply p.hom_ext
    · rw [k,← Category.assoc,v,Category.assoc]
    rw [t,r]
  rw [← l,← a,z]

theorem Graphs.generic_ideal (s : Slot) :
    ((G.ideal w s).comap γ).comap B.n₀ = (G.sec s).ker.comap x.q := by
  rw [ideal,← comap_comp,← comap_comp,Category.assoc,B.same,G.original_ideal]
end

section
/-! I, §7.2. One ideal carries the specified weight at one node and zero at the other. -/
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
    [IsLocallyNoetherian y.target] [IsLocallyNoetherian Z]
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
variable (G : Graphs s₀)
open Reciprocal

def longWeight (n : ℕ) : Slot → ℕ := Sum.elim (fun i => (i.val+1)*n) (fun _ => 0)

def shortWeight (n : ℕ) : Slot → ℕ := Sum.elim (fun _ => 0) (fun i => (i.val+1)*n)

omit [IsLocallyNoetherian Z] in
include D in
theorem Graphs.section_after (s : Slot) :
    ∃ σ : SpecOf (PowerSeries K) ⟶ R, σ ≫ π = 𝟙 _ ∧ G.ideal w s = σ.ker := by
  have := y.proper
  obtain ⟨σ,b,_,e⟩ := pullback_mark w D _ (G.image_section s)
  exact ⟨σ,b,e.symm⟩

theorem CoherentRoots.at_slot (h : CoherentRoots G B)
    (d : IsPullback k b y.base (origin K))
    (e : IsPrimitiveRoot ξ (16*n)) (f : IsPrimitiveRoot η (6*n)) (s : Slot) :
    Nonempty (AtNode B.charts.long e (longWeight n s) (G.ideal w s)) ∧
    Nonempty (AtNode B.charts.short f (shortWeight n s) (G.ideal w s)) ∧
    u.D.O ≤ B.i ⁻¹ᵁ (G.ideal w s).support.compl := by
  cases s with
  | inl i =>
    let a := G.long _ (Nat.succ_pos _) i.isLt
    have t : G.ideal w (.inl i) = a.coarse.σ.ker.comap w :=
      congrArg (fun σ : SpecOf (PowerSeries K) ⟶ y.target => σ.ker.comap w) a.image
    rw [t]
    obtain ⟨p,q⟩ := h.long B G d e _ (Nat.succ_pos _) i.isLt
    refine ⟨p,⟨(unitNode B.charts.short f).extend ?_⟩,fun z v => q z ((u.D.mem z).mp v).1⟩
    rw [completedIdeal,completedIdeal,stalkIdeal_top,
      stalkIdeal_eq_top_of_notMem_support _ (q _ u.D.distinct.symm)]
  | inr i =>
    let a := G.short _ (Nat.succ_pos _) i.isLt
    have t : G.ideal w (.inr i) = a.coarse.σ.ker.comap w :=
      congrArg (fun σ : SpecOf (PowerSeries K) ⟶ y.target => σ.ker.comap w) a.image
    rw [t]
    obtain ⟨p,q⟩ := h.short B G d f _ (Nat.succ_pos _) i.isLt
    refine ⟨⟨(unitNode B.charts.long e).extend ?_⟩,p,fun z v => q z ((u.D.mem z).mp v).2⟩
    rw [completedIdeal,completedIdeal,stalkIdeal_top,
      stalkIdeal_eq_top_of_notMem_support _ (q _ u.D.distinct)]
end

section
/-! I, §7.2. The pole on the marked curve obtained from any admissible coarse section. -/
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
variable (G : Graphs s₀)
open Reciprocal
open EPI.FastChain.LineCover (withPole_opposite)

def Ramified.cut (I : R.IdealSheafData) : A.C.ideal.subscheme.IdealSheafData :=
  (I.comap γ).comap B.n₀

theorem Ramified.cut_cartier {I : R.IdealSheafData} (h : SectionOrUnit π I) :
    (B.cut I).IsEffectiveCartier := by
  have := B.proper
  have := A.smoothF
  have := Disk.curve_proper A.C
  rcases h with rfl|⟨σ,w,rfl⟩
  · rw [cut,comap_top,comap_top]
    exact isEffectiveCartier_top _
  obtain ⟨t,a,_,b⟩ := pullback_mark (B.n₀ ≫ γ) (B.geometric.paste_horiz q) σ w
  exact rational_cartier (K:=Geometric K) ⟨t,a,((comap_comp _ _ _).symm.trans b.symm)⟩

def Ramified.pole {I : R.IdealSheafData} (h : SectionOrUnit π I) :
    LineBundleClass A.C.ideal.subscheme :=
  LineBundleClass.mk (withPole (B.cut_cartier h))

theorem Graphs.sections (s : Slot) (D : IsPullback w π y.base (powerBase K hn)) :
    SectionOrUnit π (G.ideal w s) :=
  Or.inr (G.section_after (D:=D) s)

theorem Graphs.pole (s : Slot) :
    B.pole (G.sections s D) = LineBundleClass.pullback x.q (G.divisor o l d r g s) := by
  have e := G.generic_ideal B s
  have v := B.cut_cartier (G.sections s D)
  change ((G.ideal w s).comap γ |>.comap B.n₀).IsEffectiveCartier at v
  rw [e] at v
  unfold Ramified.pole divisor
  rw [withPole_opposite,withPole_opposite,LineBundleClass.pullback_inv,
    (G.sec_cartier o l d r g s).pullback_mk_toInvertibleSheaf v]
  congr 3
end

section
/-! I, §7.2. Every section ideal gives an actual line on the common fraction curve. -/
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
variable (G : Graphs s₀)
open Reciprocal
open EPI.FastChain.LineCover (withPole_opposite)

include B in
theorem Ramified.fraction_curve : IsProper α ∧ SmoothOfRelativeDimension 1 α := by
  let p := PlaneBase.ofRing B.embedding
  let : Algebra (Laurent K) (Geometric K) := B.embedding.toAlgebra
  have f : Flat p := Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat (Laurent K) (Geometric K)))
  have t : Surjective p := ⟨fun _ => ⟨closedPoint (Geometric K),Subsingleton.elim _ _⟩⟩
  have c : QuasiCompact p := inferInstance
  exact ⟨MorphismProperty.of_isPullback q B.proper,
    MorphismProperty.of_isPullback_of_descendsAlong (P:=@SmoothOfRelativeDimension 1)
      (Q:= @Surjective ⊓ @Flat ⊓ @QuasiCompact) B.geometric.flip ⟨⟨t,f⟩,c⟩ A.smoothF⟩

include B in
theorem Ramified.fraction_cartier {I : R.IdealSheafData} (h : SectionOrUnit π I) :
    (I.comap γ).IsEffectiveCartier := by
  have := B.proper
  obtain ⟨a,c⟩ := B.fraction_curve
  rcases h with rfl|⟨σ,w,rfl⟩
  · rw [comap_top]; exact isEffectiveCartier_top _
  obtain ⟨t,r,_,z⟩ := pullback_mark γ q σ w
  rw [← z]
  have := t.isClosedImmersion_of_comp_eq_id r
  exact Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id t r ⊤ (Set.subset_univ _)

def Ramified.pointLine {I : R.IdealSheafData} (h : SectionOrUnit π I) :
    LineBundleClass Y :=
  LineBundleClass.mk (withPole (B.fraction_cartier h))

theorem Ramified.pointLine_pull {I : R.IdealSheafData} (h : SectionOrUnit π I) :
    LineBundleClass.pullback B.n₀ (B.pointLine h) = B.pole h := by
  rw [pointLine,pole,withPole_opposite,withPole_opposite,LineBundleClass.pullback_inv,
    (B.fraction_cartier h).pullback_mk_toInvertibleSheaf (B.cut_cartier h)]
  rfl
end

section
/-! I, §7.2. Realize the original class itself over the new fraction field. -/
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
variable (G : Graphs s₀)
open Reciprocal
open EPI.FastChain.LineCover (withPole_opposite)

/-- Put back the signed horizontal divisor on the fraction fibre, after
pulling the descended residual line to the ramified model. -/
def Graphs.fraction (C : LineBundleClass y.target) (m : Ten → ℤ) :
    LineBundleClass Y :=
  LineBundleClass.pullback γ (LineBundleClass.pullback w C) *
    correction (fun i => B.pointLine (G.sections i D)) (vertexValue m ∘ atSlot)

theorem Graphs.fraction_pull (C : LineBundleClass y.target) (m : Ten → ℤ) :
    LineBundleClass.pullback B.n₀ (G.fraction B C m) =
      LineBundleClass.pullback (x.q ≫ y.c) C *
      correction (fun i => LineBundleClass.pullback x.q (G.divisor o l d r g i))
        (vertexValue m ∘ atSlot) := by
  rw [fraction,LineBundleClass.pullback_mul,LineBundleClass.pullback_comp,
    LineBundleClass.pullback_comp,Category.assoc,B.same,correction_pull]
  exact congrArg (fun f => LineBundleClass.pullback (x.q ≫ y.c) C *
    correction f (vertexValue m ∘ atSlot)) (funext (fun i =>
      (B.pointLine_pull _).trans (G.pole o l d r g B i)))

variable {o l d r g G}

theorem Factor.generic_iso {L : InvertibleSheaf (swiftStrict V t).subscheme} {m : Ten → ℤ}
    (F : Factor o l d r g G L m)
    {T₀ : InvertibleSheaf A.C.ideal.subscheme} (e : (lineOn x.q L).obj ≅ T₀.obj) :
    ∃ T : InvertibleSheaf Y, LineBundleClass.mk T = G.fraction B F.coarse m ∧
      Nonempty ((lineOn B.n₀ T).obj ≅ T₀.obj) := by
  obtain ⟨T,h⟩ := LineBundleClass.mk_surjective (G.fraction B F.coarse m)
  refine ⟨T,h,?_⟩
  apply mk_eq_mk_iff.mp
  rw [lineOn,← pullback_mk,h,G.fraction_pull o l d r g B,← F.restrict]
  exact mk_eq_mk_iff.mpr ⟨e⟩
end

section
/-! I, §7.2. The two given lines and the marked ideal on the same ramified family. -/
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
variable (G : Graphs s₀)
open Reciprocal

/-- On one and the same fraction curve the signed products realize both
given lines, and the section cuts precisely the prescribed marking. -/
theorem Graphs.given_lines (d₀ : IsPullback k b y.base (origin K)) {D₀ : Div}
    (hd : Nonnegative D₀) :
    ∃ (L : Factor o l d r g G (actualOriginalSwiftScalarBundle a t D₀) (oldClass D₀).2)
      (H : Factor o l d r g G (actual_swift_model_conormal a h) (fun _ => 1))
      (T M : InvertibleSheaf Y),
      LineBundleClass.mk T = G.fraction B L.coarse (oldClass D₀).2 ∧
      LineBundleClass.mk M = G.fraction B H.coarse (fun _ => 1) ∧
      Nonempty ((lineOn B.n₀ T).obj ≅ (A.fastOn D₀).obj) ∧
      Nonempty ((lineOn B.n₀ M).obj ≅ (conormalBundle A.C.cartier).obj) ∧
      (B.σ.ker.comap γ).comap B.n₀ = A.markAtThree := by
  obtain ⟨⟨L⟩,⟨H⟩⟩ := G.factors o l d r g d₀ D₀
  obtain ⟨T,e,r⟩ := L.generic_iso B (T₀:=A.fastOn D₀) (x.line D₀ hd)
  obtain ⟨M,f,s⟩ := H.generic_iso B (T₀:=conormalBundle A.C.cartier) x.det
  exact ⟨L,H,T,M,e,f,r,s,B.mark⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
