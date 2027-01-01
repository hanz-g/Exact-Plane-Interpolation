import EPIPaperICommonFastModelCoherentPair
import EPIPaperICommonFastModelActualCoefficients
import EPIPaperIBridgeComparisonClosedCounit
import EPIPaperICommonSymmetricTriangularGraph

/-! I, §7.5. One affine overlap suffices for the lift. The first pencil chart is the complement of the mark and stays affine after ramification. Lift the off-diagonal coefficient and its action on all powers. -/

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
/-! I, §7.5. The complement of the marked section is affine on the actual ramified total curve. -/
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
open EPI.FastChain.Coarse

/-- The first affine chart of the finite map is precisely the
complement of the marked point. This remains true after ramification. -/
theorem Ramified.outside : B.σ.ker.support.compl = w ⁻¹ᵁ y.chart 0 := by
  have := y.proper
  have := y.contraction
  have := x.smoothing.family.proper
  have s := x.section₀.isClosedImmersion_of_comp_eq_id x.base
  have t := (x.section₀ ≫ y.c).isClosedImmersion_of_comp_eq_id (x.coarse y).2.2.2.1
  rw [B.kernel,compl_support_comap]
  suffices (x.section₀ ≫ y.c).ker.support.compl = y.chart 0 by rw [this]
  ext z
  change z ∉ ((x.section₀ ≫ y.c).ker.support : Set y.target) ↔ z ∈ y.chart 0
  rw [Scheme.Hom.support_ker,(x.section₀ ≫ y.c).isClosedEmbedding.isClosed_range.closure_eq]
  constructor
  · intro h
    obtain ⟨r,rfl⟩ := y.c.surjective z
    change r ∈ y.c ⁻¹ᵁ y.chart 0
    rw [y.outside]
    change r ∉ (x.section₀.ker.support : Set _)
    rw [Scheme.Hom.support_ker,x.section₀.isClosedEmbedding.isClosed_range.closure_eq]
    rintro ⟨a,rfl⟩
    exact h ⟨a,rfl⟩
  rintro h ⟨a,rfl⟩
  change x.section₀ a ∈ y.c ⁻¹ᵁ y.chart 0 at h
  rw [y.outside] at h
  exact h (show x.section₀ a ∈ (x.section₀.ker.support : Set _) by
    rw [Scheme.Hom.support_ker]; exact subset_closure ⟨a,rfl⟩)

theorem Ramified.punctured_affine : IsAffineOpen B.σ.ker.support.compl := by
  have := B.finite
  rw [B.outside]
  exact (y.affine _).preimage w
end

section
/-! I, §7.5. Shrink around the section as needed. The complement and the intersection stay affine. -/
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
open EPI.FastChain.Coarse
open CategoryTheory.Limits

theorem Ramified.cover {O : R.Opens} (s : ⊤ ≤ B.σ ⁻¹ᵁ O) :
    O ⊔ B.σ.ker.support.compl = ⊤ := by
  have := B.proper
  have := B.σ.isClosedImmersion_of_comp_eq_id B.base
  refine top_unique (fun z _ => ?_)
  by_cases h : z ∈ (B.σ.ker.support : Set R)
  · rw [Scheme.Hom.support_ker,B.σ.isClosedEmbedding.isClosed_range.closure_eq] at h
    obtain ⟨a,rfl⟩ := h
    exact Or.inl (s (show a ∈ (⊤ : (SpecOf (PowerSeries K)).Opens) from trivial))
  exact Or.inr h

theorem Ramified.overlap_affine {O : R.Opens} (t : IsAffineOpen O) :
    IsAffineOpen (O ⊓ B.σ.ker.support.compl) := by
  have := B.proper
  have : IsSeparated (terminal.from R) := by
    rw [← terminal.comp_from π]
    infer_instance
  exact t.inf B.punctured_affine

theorem Ramified.inside_affine {O : R.Opens} (z : B.σ (closedPoint (PowerSeries K)) ∈ O) :
    ∃ U : R.Opens, U ≤ O ∧ IsAffineOpen U ∧ ⊤ ≤ B.σ ⁻¹ᵁ U ∧
      U ⊔ B.σ.ker.support.compl = ⊤ ∧ IsAffineOpen (U ⊓ B.σ.ker.support.compl) := by
  obtain ⟨_,⟨U,a,rfl⟩,p,v⟩ := R.isBasis_affineOpens.exists_subset_of_mem_open z O.isOpen
  have s : ⊤ ≤ B.σ ⁻¹ᵁ U := (Scheme.preimage_eq_top_of_closedPoint_mem B.σ p).ge
  exact ⟨U,v,a,s,B.cover s,B.overlap_affine a⟩
end

section
/-! I, §7.5. Both the coefficient section and the scalar transition can be lifted on one affine intersection. -/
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
open TwoWeights.BridgeComparison
variable {G : Graphs s₀} {C : LineBundleClass y.target} {M : InvertibleSheaf Y}
    (H : TotalLine B G e₀ f₀ C (fun _ => 1) M)

/-- On the actual two-open cover one lifts an extension transition
directly on the affine overlap. No cohomology dimension comparison,
negativity hypothesis or simultaneous lifting of several twists. -/
theorem Auxiliary.lift_transition (r : ℕ) (O : R.Opens) (v : IsAffineOpen O) :
    let W := O ⊓ B.σ.ker.support.compl
    Function.Surjective (B.i.pullbackSections (classes (F.obj r) H.obj) W) ∧
    Function.Surjective (B.i.app W) := by
  have := (F.coefficient H r).1
  have a := B.overlap_affine v
  exact ⟨surjective_pull B.i _ _ a,B.i.app_surjective _ a⟩

/-- Choose such a cover simultaneously avoiding every graph on the
ordinary side. Any further affine shrink around the mark still works. -/
theorem Auxiliary.cover (g : ⊤ ≤ B.σ ⁻¹ᵁ G.ordinary w) :
    ∃ O : R.Opens, O ≤ B.U ∧ O ≤ G.ordinary w ∧ O ≤ (F.I*F.J).support.compl ∧
      IsAffineOpen O ∧ ⊤ ≤ B.σ ⁻¹ᵁ O ∧ O ⊔ B.σ.ker.support.compl = ⊤ ∧
      IsAffineOpen (O ⊓ B.σ.ker.support.compl) := by
  let U := B.U ⊓ G.ordinary w ⊓ (F.I*F.J).support.compl
  have m : B.σ (closedPoint (PowerSeries K)) ∈ U :=
    ⟨⟨B.marked trivial,g trivial⟩,F.marked trivial⟩
  obtain ⟨O,e,a⟩ := B.inside_affine m
  exact ⟨O,e.trans (inf_le_left.trans inf_le_left),
    e.trans (inf_le_left.trans inf_le_right),e.trans inf_le_right,a⟩
end

section
/-! I, §7.5. Lift a scalar on the affine overlap. Its action and its inverse specialize simultaneously in all symmetric powers. -/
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
open EPI.FastChain.Coarse
open TwoWeights.BinaryFrame.AffineParameters

/-- One lift of the off-diagonal coefficient works simultaneously in all
symmetric powers. Its negative gives the inverse transition. -/
theorem Ramified.lift_shear (O : R.Opens) (a : IsAffineOpen O) :
    let W := O ⊓ B.σ.ker.support.compl
    ∀ t : Γ(Z,B.i ⁻¹ᵁ W), ∃ T : Γ(R,W), B.i.app W T = t ∧
      ∀ (m : ℕ) (v : Fin (m+1) → Γ(R,W)),
        shear (-T) m (shear T m v) = v ∧
        B.i.app W ∘ (shear T m v) = shear t m (B.i.app W ∘ v) ∧
        B.i.app W ∘ (shear (-T) m v) = shear (-t) m (B.i.app W ∘ v) := by
  intro W t
  obtain ⟨T,rfl⟩ := B.i.app_surjective W (B.overlap_affine a) t
  refine ⟨T,rfl,fun m v => ⟨shear_inverse _ _,?_,?_⟩⟩
  · ext i
    change (B.i.app W).hom (shift 1 T v i) = shift 1 ((B.i.app W).hom T) ((B.i.app W).hom ∘ v) i
    rw [map_shift,map_one]
  ext i
  change (B.i.app W).hom (shift 1 (-T) v i) = shift 1 (-((B.i.app W).hom T)) ((B.i.app W).hom ∘ v) i
  rw [map_shift,map_neg,map_one]
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
