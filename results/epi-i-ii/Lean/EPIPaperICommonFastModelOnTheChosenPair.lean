import EPIPaperICommonFastModelTheActualLift

/-! I, §§6–7.5. Both families of chain data give the required degeneration on the fixed fast curve. -/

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
/-! I, §7.5. The two chain tests suffice on the actual contracted family. -/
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
variable {u : OriginalFrame x y ψ k b}
open EPI.FastChain.Descent
open EPI.FastChain (inner LongModel ShortModel UnitTwist)
open EPI.FastChain.Pole (paired)
open CategoryTheory.Limits
open Cusp (fast)
variable {D₀ : Div} {z μ' : ℤ} {lam σ₀ : ℚ} {n N : ℕ}

include o l d r g in
theorem OriginalNodes.degenerates (s₀ : OriginalNodes x y u)
    (d₀ : IsPullback k b y.base (origin K)) (hd : Nonnegative D₀) (hp : 0 < n)
    (L : LongModel n ((oldClass D₀).2 ∘ Slots.positions) z lam)
    (S : ShortModel n ((oldClass D₀).2 ∘ Slots.positions) μ' σ₀)
    (wl : ∀ j : Fin (N+1), ∃ a b, UnitTwist (inner 15 n) (L.degree N j.val) a b)
    (ws : ∀ j : Fin (N+1), ∃ a b, UnitTwist (inner 5 n) (S.degree N j.val) a b) :
    A.degenerates D₀ N (paired N (inner 15 n) (inner 5 n) (L.degree N) (S.degree N)) := by
  obtain ⟨G⟩ := s₀.graphs d₀
  have D := IsPullback.of_hasPullback y.base (powerBase K hp.ne')
  have q := IsPullback.of_hasPullback (pullback.snd y.base (powerBase K hp.ne'))
    (PlaneBase.ofRing (algebraMap (PowerSeries K) (Laurent K)))
  obtain ⟨B⟩ := s₀.ramified D q d₀
  obtain ⟨B',c,_⟩ := G.coherent B
  have : NeZero n := ⟨hp.ne'⟩
  obtain ⟨ξ,e₀⟩ := EPI.FastChain.tame_root (16*n) K
  obtain ⟨η,f₀⟩ := EPI.FastChain.tame_root (6*n) K
  obtain ⟨P₀⟩ := G.ordered_lines o l d r g B' e₀ f₀ L S c d₀ hd
  exact P₀.degenerates wl ws
end

section
/-! I, §7.5. Produce the degeneration for any admissible class directly on the fixed pair. -/
open EPI.FastChain (inner LongModel ShortModel UnitTwist)
open EPI.FastChain.Pole (paired)
open CategoryTheory.Limits
variable {D₀ : Div} {z μ' : ℤ} {lam σ₀ : ℚ} {n N : ℕ}
variable (m : μ ≠ 0) (c : Classified V P y W) (f₀ : FullPair (s:=s) (μ:=μ) P V W)

include m c f₀ in
theorem from_chains (hd : Nonnegative D₀) (hp : 0 < n)
    (L : LongModel n ((oldClass D₀).2 ∘ Slots.positions) z lam)
    (S : ShortModel n ((oldClass D₀).2 ∘ Slots.positions) μ' σ₀)
    (wl : ∀ j : Fin (N+1), ∃ a b, UnitTwist (inner 15 n) (L.degree N j.val) a b)
    (ws : ∀ j : Fin (N+1), ∃ a b, UnitTwist (inner 5 n) (S.degree N j.val) a b) :
    A.degenerates D₀ N (paired N (inner 15 n) (inner 5 n) (L.degree N) (S.degree N)) := by
  obtain ⟨a,t,h,o,l,r,d,_,⟨ψ,θ,g⟩,⟨x⟩⟩ := from_pair A m c f₀
  obtain ⟨p⟩ := quartic_pencil o l d r g x
  have := x.smoothing.family.proper
  let Y := p.contract (baseMap (swiftStrict V t) (diskMap V t))
  have q := IsPullback.of_hasPullback Y.base (origin K)
  obtain ⟨s,i,t,z,u,⟨v⟩⟩ := original_nodes o l d r g x Y q
  exact v.degenerates o l d r g q hd hp L S wl ws
end

section
/-! I, §7.5. No equality or symmetry of the nine labels is used in the geometric step. -/
open EPI.FastChain (inner LongModel ShortModel UnitTwist)
open EPI.FastChain.Pole (paired)
open CategoryTheory.Limits
variable {D₀ : Div} {z μ' : ℤ} {lam σ₀ : ℚ} {n N : ℕ}
variable (m : μ ≠ 0) (c : Classified V P y W) (f₀ : FullPair (s:=s) (μ:=μ) P V W)
open EPI.FastChain.EqualRay (Subdivision)
open EPI.FastChain.Pole (longShort)
open EPI.Mixed.Effective
open EPI.Incidence.Coble.AlgebraicGerm.EqualRay (system)

include m c f₀ in
theorem equal_degenerates {d : ℕ} {t₀ : EPI.Moment.Rotation.Model d n} (S : Subdivision t₀) :
    A.degenerates (system d n) t₀.r.n (longShort S) := by
  have h : Nonnegative (system d n) := ⟨Int.natCast_nonneg _,fun _ => Int.natCast_nonneg _⟩
  have w := EPI.FastChain.EqualRay.positive t₀
  exact from_chains m c f₀ h S.hk S.big S.small
    (fun j => ⟨_,_,S.fit.big S.big j.val (Nat.le_of_lt_succ j.isLt) w⟩)
    (fun j => ⟨_,_,S.fit.small S.small j.val (Nat.le_of_lt_succ j.isLt) w⟩)

include m c f₀ in
theorem varied_degenerates {B : Powers} {z : ℚ} (hd : Nonnegative D₀) (ha : 0 < B.a)
    (C : Chains D₀ B z) : A.degenerates D₀ (B.a.toNat-1) C.branches := by
  have w (j : Fin (B.a.toNat-1+1)) := C.ends j.val (by omega)
  exact from_chains m c f₀ hd C.hk C.big C.small
    (fun j => ⟨_,_,(w j).1⟩) (fun j => ⟨_,_,(w j).2⟩)
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
