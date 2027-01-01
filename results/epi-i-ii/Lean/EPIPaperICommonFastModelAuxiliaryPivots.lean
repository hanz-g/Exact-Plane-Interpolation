import EPIPaperICommonFastModelFourMatricesAndMark
import EPIPaperICommonCoarseFourPivotBounds

/-! I, §7.5. The four pivot divisibilities follow from the two cancelled characters in the given family. -/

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
/-! I, §7.5. The cancelled character forces integral exponents on the two exchanged pivot rows. -/
open EPI.FastChain.Descent EPI.FastChain.Coarse TwistedNode
open EPI.FastChain (left right)
variable {m j i : ℕ} {ξ : K} {a : ℕ → ℤ}

omit [CharZero K] [IsAlgClosed K] in
theorem Cancels.divides (c : Cancels ξ m j i a)
    (h : IsPrimitiveRoot ξ m) (hj : j < m) :
    (m:ℤ) ∣ left i a - (initialOrder m j : ℤ) ∧ (m:ℤ) ∣ right i a - (j:ℤ) := by
  have hm : m ≠ 0 := by omega
  have p := h.ne_zero hm
  have ne : equationAt K m j ≠ 0 := by
    intro q
    have t := (equationOrder (K:=K) hj 0).ne
    simp [q] at t
  have r : cyclicAction ξ (equationAt K m j) = ξ^(-(j:ℤ)) • equationAt K m j := by
    by_cases e : j = 0
    · simp [equationAt,e]
    rw [equationAt,ite_eq_right e,graphEquation_character m j hj.le h hm,
      zpow_neg,zpow_natCast,inv_pow]
  have s (n : ℤ) (g : ξ^n • cyclicAction ξ (equationAt K m j) = equationAt K m j) :
      (m:ℤ) ∣ n - (j:ℤ) := by
    rw [r,smul_smul,← zpow_add₀ p,← sub_eq_add_neg] at g
    exact (h.zpow_eq_one_iff_dvd _).mp (smul_left_injective K ne (g.trans (one_smul _ _).symm))
  refine ⟨?_,s _ c.2⟩
  have w := dvd_neg.mpr (s _ c.1)
  rw [initialOrder]
  split
  · rename_i q
    simpa [q] using w
  rw [Nat.cast_sub hj.le,show left i a - ((m:ℤ)-j) = -(-left i a - j) - m by abel]
  exact dvd_sub w (dvd_refl _)
end

section
/-! I, §7.5. Compute all four pivot conditions for the chosen auxiliary ideals. -/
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
open EPI.FastChain.Overlap (OnFibre fibreIdeal)

def first_shift (m : ℕ) (h : 0 < m) (x y d : ℤ × ℤ) : RowShift :=
  ⟨m,h,x.1-d.1,y.1-d.1⟩

def last_shift (m : ℕ) (h : 0 < m) (x y d : ℤ × ℤ) : RowShift :=
  ⟨m,h,y.2-d.2,x.2-d.2⟩

def Auxiliary.shifts : FourShifts where
  finite := ![
    first_shift (16*n) (Nat.pos_of_ne_zero B.charts.long.nz)
      (chain_orders (inner 15 n) L.first) (chain_orders (inner 15 n) L.second)
      (subOrders (16*n) F.long 0),
    last_shift (16*n) (Nat.pos_of_ne_zero B.charts.long.nz)
      (chain_orders (inner 15 n) L.first) (chain_orders (inner 15 n) L.second)
      (subOrders (16*n) F.long 0),
    first_shift (6*n) (Nat.pos_of_ne_zero B.charts.short.nz)
      (chain_orders (inner 5 n) S.first) (chain_orders (inner 5 n) S.second)
      (subOrders (6*n) F.short 0)]
  last := last_shift (6*n) (Nat.pos_of_ne_zero B.charts.short.nz)
      (chain_orders (inner 5 n) S.first) (chain_orders (inner 5 n) S.second)
      (subOrders (6*n) F.short 0)
  start i hi := by
    fin_cases i
    · exact (F.big.divides e₀ F.hl).1
    · exact False.elim (hi rfl)
    exact (F.small.divides f₀ F.hs).1
  paired := by
    change (↑(16*n:ℕ) : ℤ) ∣ right (inner 15 n) L.first - ((F.long:ℤ)-↑(16*n:ℕ)*↑(0:ℕ))
    simpa using (F.big.divides e₀ F.hl).2
  infinity := by
    change (↑(6*n:ℕ) : ℤ) ∣ right (inner 5 n) S.first - ((F.short:ℤ)-↑(6*n:ℕ)*↑(0:ℕ))
    simpa using (F.small.divides f₀ F.hs).2
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
