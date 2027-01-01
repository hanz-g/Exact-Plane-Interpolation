import EPIPaperICommonFastModelCoherentPair

/-! I, §7.5. Auxiliary line on the actual family. Choose the two graphs once, then vary the marking pole order freely. -/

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
/-! I, §7.5. Actual auxiliary sheaf with arbitrary positive twist at the mark. -/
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
variable {I J : R.IdealSheafData}

theorem Ramified.mark_cartier : B.σ.ker.IsEffectiveCartier := by
  have := B.proper
  have := B.σ.isClosedImmersion_of_comp_eq_id B.base
  have := B.smooth
  exact Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id B.σ B.base B.U
    (Set.range_subset_iff.mpr (fun z => B.marked (show z ∈ (⊤ : (SpecOf (PowerSeries K)).Opens) from trivial)))

include B in
theorem Ramified.double_cartier (h : SectionOrUnit π I) (v : SectionOrUnit π J) :
    ((I*J).comap γ).IsEffectiveCartier := by
  rw [comap_mul]
  exact TauCeti.isEffectiveCartier_mul (B.fraction_cartier h) (B.fraction_cartier v)

/-- The two graph equations already supply the correct signs for A.
Twisting by the ordinary marked divisor does not alter the characters. -/
def Ramified.aux (I : R.IdealSheafData) (r : ℕ) : R.Modules :=
  product (poleLine B.mark_cartier r).obj I.sheaf

theorem Ramified.aux_finite (I : R.IdealSheafData) (r : ℕ) :
    (B.aux I r).IsFinitePresentation := by
  have := B.proper
  have : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian π
  have := finite_ideal I
  have := Scheme.Modules.isFinitePresentation_of_isInvertible (poleLine B.mark_cartier r).obj
  exact finite_product _ _

theorem Ramified.aux_regular (I : R.IdealSheafData) (r : ℕ) : Regular (B.aux I r) :=
  (regular_ideal I).prod _
end

section
/-! I, §7.5. The ideal product is already Cartier on the generic curve. Outside the graphs retain just the marked twist. -/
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
variable {I J : R.IdealSheafData}

theorem Ramified.aux_along (h : SectionOrUnit π I) (v : SectionOrUnit π J) (r : ℕ) :
    Along γ (B.aux (I*J) r)
      (LineBundleClass.pullback γ (LineBundleClass.mk (poleLine B.mark_cartier r)) *
        LineBundleClass.mk (B.double_cartier h v).toInvertibleSheaf) := by
  have := flat_fraction (q:=q)
  have := B.proper
  have : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian π
  have := Scheme.Modules.isFinitePresentation_of_isInvertible (poleLine B.mark_cartier r).obj
  exact (along_line γ _).prod (along_ideal γ _)

theorem Ramified.aux_away (I : R.IdealSheafData) (r : ℕ) (O : R.Opens)
    (d : O ≤ I.support.compl) :
    Along O.ι (B.aux I r)
      (LineBundleClass.pullback O.ι (LineBundleClass.mk (poleLine B.mark_cartier r))) := by
  have := B.proper
  have : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian π
  have := Scheme.Modules.isFinitePresentation_of_isInvertible (poleLine B.mark_cartier r).obj
  have t : Along O.ι I.sheaf 1 := along_disjoint _ (fun z _ => d z.property)
  simpa only [mul_one,Ramified.aux] using (along_line O.ι (poleLine B.mark_cartier r)).prod t
end

section
/-! I, §7.5. Select the two auxiliary graph ideals once, before increasing the pole order at the ordinary marked point. -/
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
open TwistedNode
open EPI.FastChain (inner inner_succ left right LongModel ShortModel)
variable (e : IsPrimitiveRoot ξ (16*n)) (f₀ : IsPrimitiveRoot η (6*n))
    {m : Ten → ℤ} {z μ' : ℤ} {lam σ₀ : ℚ}
    (L : LongModel n m z lam) (S : ShortModel n m μ' σ₀)

/-- The auxiliary ideal is fixed once for both branches of each
node, independently of how much pole order will be used at P. -/
structure Auxiliary where
  I : R.IdealSheafData
  J : R.IdealSheafData
  i : SectionOrUnit π I
  j : SectionOrUnit π J
  long : ℕ
  short : ℕ
  hl : long < 16*n
  hs : short < 6*n
  l : AtNode B.charts.long e long (I*J)
  s : AtNode B.charts.short f₀ short (I*J)
  big : Cancels ξ (16*n) long (inner 15 n) L.first
  small : Cancels η (6*n) short (inner 5 n) S.first
  ordinary : u.D.O ≤ B.i ⁻¹ᵁ (I*J).support.compl
  marked : ⊤ ≤ B.σ ⁻¹ᵁ (I*J).support.compl

theorem choose_auxiliary : Nonempty (Auxiliary B e f₀ L S) := by
  obtain ⟨I,J,a,b,p,q,v,z,⟨r⟩,⟨d⟩,w,t,i,f⟩ := B.for_model e f₀ L S
  exact ⟨⟨I,J,p,q,a,b,v,z,r,d,w,t,i,f⟩⟩
end

section
/-! I, §7.5. The prescribed generic line and the ordinary restriction for every positive twist. Retain the same model determinant. -/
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

def Auxiliary.obj (r : ℕ) : R.Modules := B.aux (F.I*F.J) r

def Auxiliary.generic (r : ℕ) : LineBundleClass Y :=
  LineBundleClass.pullback γ (LineBundleClass.mk (poleLine B.mark_cartier r)) *
    LineBundleClass.mk (B.double_cartier F.i F.j).toInvertibleSheaf

theorem Auxiliary.fraction (r : ℕ) : Along γ (F.obj r) (F.generic r) :=
  B.aux_along F.i F.j r

theorem Auxiliary.common (G : Graphs s₀) (O : R.Opens) (t : O ≤ G.ordinary w)
    (s : O ≤ (F.I*F.J).support.compl) (r : ℕ) {M : R.Modules}
    {C : LineBundleClass y.target} {a : Ten → ℤ} (f : G.realizes (w:=w) C a M) :
    Along O.ι (F.obj r) (LineBundleClass.pullback O.ι (LineBundleClass.mk (poleLine B.mark_cartier r))) ∧
    Along O.ι M (LineBundleClass.pullback (O.ι ≫ w) C) := by
  have := B.proper
  have : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian π
  refine ⟨B.aux_away _ _ O s,?_⟩
  rw [← LineBundleClass.pullback_comp]
  exact Twist.away _ f (fun i z _ => G.ordinary_le i (t z.property))
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
