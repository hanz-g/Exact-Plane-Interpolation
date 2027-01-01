import EPIPaperICommonFastModelBothCharacters

/-! I, §7.5. The actual auxiliary twist cancels both exchanged generators for the selected rational slopes. -/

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
/-! I, §7.5. One equation cancels the exchanged generators at both ends of a loop. -/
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

/-- The left generator has eigenvalue ξ^(-L), the right generator has
eigenvalue ξ^R. The same equation cancels both, even at integral weights. -/
def Cancels (ξ : K) (m j i : ℕ) (a : ℕ → ℤ) : Prop :=
  ξ^(-left i a) • cyclicAction ξ (equationAt K m j) = equationAt K m j ∧
  ξ^(right i a) • cyclicAction ξ (equationAt K m j) = equationAt K m j

omit [CharZero K] [IsAlgClosed K] in
theorem cancels_pair {i m j : ℕ} (a : ℕ → ℤ) (e : i+1=m)
    (h : IsPrimitiveRoot ξ m)
    (k : cyclicAction ξ (equationAt K m j) = ξ^(left i a) • equationAt K m j) :
    Cancels ξ m j i a := by
  subst m
  have p := h.ne_zero (Nat.succ_ne_zero i)
  have r : ξ^(right i a) * ξ^(left i a) = 1 := by
    rw [mul_comm,← zpow_add₀ p,EPI.FastChain.ends,← Nat.cast_succ,zpow_mul,zpow_natCast,
      h.pow_eq_one,one_zpow]
  rw [Cancels,k,smul_smul,smul_smul,r,← zpow_add₀ p,neg_add_cancel,zpow_zero,one_smul]
  exact ⟨rfl,rfl⟩
end

section
/-! I, §7.5. Choose the auxiliary twist for the actual two slope parameters. -/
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

/-- The actual auxiliary factor for the first column of the prescribed rank-two
model. Its equation cancels all four characters, with the exchange at each node. -/
theorem Ramified.for_model (h₀ : IsPrimitiveRoot ξ (16*n)) (h₁ : IsPrimitiveRoot η (6*n))
    {m : Ten → ℤ} {z μ : ℤ} {lam σ₀ : ℚ}
    (L : LongModel n m z lam) (M : ShortModel n m μ σ₀) :
    ∃ (I J : R.IdealSheafData) (j₀ j₁ : ℕ), SectionOrUnit π I ∧ SectionOrUnit π J ∧
      j₀ < 16*n ∧ j₁ < 6*n ∧
      Nonempty (AtNode B.charts.long h₀ j₀ (I*J)) ∧
      Nonempty (AtNode B.charts.short h₁ j₁ (I*J)) ∧
      Cancels ξ (16*n) j₀ (inner 15 n) L.first ∧
      Cancels η (6*n) j₁ (inner 5 n) M.first ∧
      u.D.O ≤ B.i ⁻¹ᵁ (I*J).support.compl ∧ ⊤ ≤ B.σ ⁻¹ᵁ (I*J).support.compl := by
  obtain ⟨I,J,a,b,p,q,v,z,r,d,w,t,e,f⟩ :=
    B.auxiliary h₀ h₁ (left (inner 15 n) L.first) (left (inner 5 n) M.first)
  have o := Nat.pos_of_ne_zero hn
  exact ⟨I,J,a,b,p,q,v,z,r,d,cancels_pair _ ((inner_succ 15 o).trans (Nat.mul_comm n 16)) h₀ w,
    cancels_pair _ ((inner_succ 5 o).trans (Nat.mul_comm n 6)) h₁ t,e,f⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
