import EPIPaperICommonFastModelRationalPointPresentation
import EPIPaperICommonFastModelRootPairing

/-! I, §7.2. Represent both descended lines with ordinary orders on the four ends, keep the degree at infinity, and identify all integers in the two rank tests. -/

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
/-! I, §7.2. Choose the four coarse orders in the same coordinate as the two jets. -/
open EPI.FastChain (LongModel ShortModel)
open Cusp (systemClass fast)
variable {n : ℕ} {m : Ten → ℤ} {z μ' : ℤ} {lam v₀ : ℚ}
    (L : LongModel n m z lam) (S : ShortModel n m μ' v₀)

/-- Place the ordinary degree at the fourth end. The first three ends
use finite coordinates and the fourth is infinity. -/
def scalar_orders (E : ℤ) : Fin 4 → ℤ :=
  ![-L.sc 1, -L.sc 15, -S.sc 1, E - S.sc 5]

def det_orders : Fin 4 → ℤ :=
  ![-L.det 1, -L.det 15, -S.det 1, -S.det 5]

variable {D : Div}

theorem ordinary_orders (hn : 0 < n)
    (L : LongModel n ((oldClass D).2 ∘ Slots.positions) z lam)
    (S : ShortModel n ((oldClass D).2 ∘ Slots.positions) μ' v₀) :
    (∑ i, scalar_orders L S (pair D fast) i) = pair (systemClass 1 1 0) (oldClass D) ∧
    (∑ i, det_orders L S i) = 0 := by
  obtain ⟨a,b⟩ := shift_sum D hn L S
  simp [Fin.sum_univ_four,scalar_orders,det_orders]
  omega
end

section
/-! I, §7.2. Both given residual line classes on the marked normalization in the chosen four-point presentations. -/
variable {o l d r g}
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
variable {u : OriginalFrame x y ψ k b} {s₀ : OriginalNodes x y u} {G : Graphs s₀}
open Cusp (systemClass fast)
open ModifiedCentre (actual_swift_central_line_conormal_degree)
variable {D : Div}
    (F : Factor o l d r g G (actualOriginalSwiftScalarBundle a t D) (oldClass D).2)
    (H : Factor o l d r g G (actual_swift_model_conormal a h) (fun _ => 1))
open EPI.FastChain (LongModel ShortModel)
variable {n : ℕ} {z μ' : ℤ} {lam v₀ : ℚ}
    (L : LongModel n ((oldClass D).2 ∘ Slots.positions) z lam)
    (S : ShortModel n ((oldClass D).2 ∘ Slots.positions) μ' v₀)

theorem normalization_lines (q : IsPullback k b y.base (origin K)) (hn : 0 < n) :
    ∃ c : ∀ i, (u.D.q i).ker.IsEffectiveCartier,
      LineBundleClass.pullback u.D.ν (LineBundleClass.pullback k F.coarse) =
        correction (fun i => LineBundleClass.mk (withPole (c i)))
          (scalar_orders L S (pair D fast)) ∧
      LineBundleClass.pullback u.D.ν (LineBundleClass.pullback k H.coarse) =
        correction (fun i => LineBundleClass.mk (withPole (c i))) (det_orders L S) := by
  let : (space K 1).Over (SpecOf K) := ⟨ground K 1⟩
  obtain ⟨c,h⟩ := on_four_points (CurveEuler.standard K) (CurveEuler.standard_ground K)
    u.D.q u.D.rational
  obtain ⟨a,b⟩ := ordinary_orders (D:=D) hn L S
  exact ⟨c,h _ _ ((F.scalar_degree q).trans a.symm),h _ _ ((H.det_degree q).trans b.symm)⟩
end

section
/-! I, §7.2. Exact integer orders in the regular frames, before taking any floors. -/
open EPI.FastChain (LongModel ShortModel)
open Cusp (systemClass fast)
variable {n : ℕ} {m : Ten → ℤ} {z μ' : ℤ} {lam v₀ : ℚ}
    (L : LongModel n m z lam) (S : ShortModel n m μ' v₀)
open EPI.FastChain (Model)

/-- Orders of the rational frame of a line on the two regular axes,
including the chosen ordinary orders on the coarse normalization. -/
def paired_orders (r : ℕ) (f : Slot → ℕ) (m : Ten → ℤ) (a b : ℤ) : ℤ × ℤ :=
  (r*a + contribution (initialOrder r ∘ f) m, r*b + contribution f m)

def chain_orders (r : ℕ) (d : ℕ → ℤ) : ℤ × ℤ :=
  (EPI.FastChain.left r d, EPI.FastChain.right r d)

theorem paired_translation {r : ℕ} {f : Slot → ℕ} {u : ℕ → ℤ}
    (hn : 0 < n)
    (h : contribution (initialOrder ((r+1)*n) ∘ f) m = n*EPI.FastChain.left r u ∧
      contribution f m = n*EPI.FastChain.right r u)
    {c : ℕ → ℤ} (a : c 0 = 0) (b : c (r+1) = 0) (E : ℤ) :
    paired_orders ((r+1)*n) f m (-c 1) (E - c r) =
      (0,(((r+1)*n : ℕ):ℤ)*E) +
      chain_orders (EPI.FastChain.inner r n) (stretch r n (EPI.FastChain.change u c)) := by
  obtain ⟨p,q⟩ := translated hn h a b
  rw [paired_orders,chain_orders,← p,← q]
  ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring

theorem order_sum (r : ℕ) (a b : ℕ → ℤ) :
    chain_orders r (a+b) = chain_orders r a + chain_orders r b := by
  simp only [chain_orders,EPI.FastChain.left_add,EPI.FastChain.right_add,Prod.mk_add_mk]
end

section
/-! I, §7.2. Match the scalar and determinant orders to the two chains before pairing columns. -/
open EPI.FastChain (LongModel ShortModel)
open Cusp (systemClass fast)
variable {n : ℕ} {m : Ten → ℤ} {z μ' : ℤ} {lam v₀ : ℚ}
    (L : LongModel n (m ∘ Slots.positions) z lam)
    (S : ShortModel n (m ∘ Slots.positions) μ' v₀)
open EPI.FastChain (inner change)

theorem scalar_axis_orders (hn : 0 < n) (E : ℤ) :
    let a := scalar_orders L S E
    paired_orders (16*n) (longWeight n) m (a 0) (a 1) =
      chain_orders (EPI.FastChain.inner 15 n)
        (stretch 15 n (EPI.FastChain.change (bigLoop (m ∘ Slots.positions)) L.sc)) ∧
    paired_orders (6*n) (shortWeight n) m (a 2) (a 3) =
      (0,((6*n : ℕ) : ℤ)*E) + chain_orders (EPI.FastChain.inner 5 n)
        (stretch 5 n (EPI.FastChain.change (smallLoop (m ∘ Slots.positions)) S.sc)) := by
  have a := paired_translation hn (long_orders hn m) L.vertical.1 L.vertical.2.1 0
  rw [zero_sub,mul_zero,Prod.mk_zero_zero,zero_add] at a
  exact ⟨a,paired_translation hn (short_orders hn m) S.vertical.1 S.vertical.2.1 E⟩

theorem det_axis_orders (hn : 0 < n) :
    let a := det_orders L S
    paired_orders (16*n) (longWeight n) (fun _ => 1) (a 0) (a 1) =
      chain_orders (EPI.FastChain.inner 15 n) L.first +
      chain_orders (EPI.FastChain.inner 15 n) L.second ∧
    paired_orders (6*n) (shortWeight n) (fun _ => 1) (a 2) (a 3) =
      chain_orders (EPI.FastChain.inner 5 n) S.first +
      chain_orders (EPI.FastChain.inner 5 n) S.second := by
  have a := paired_translation hn (long_orders hn (fun _ => 1))
    L.vertical.2.2.1 L.vertical.2.2.2 0
  have b := paired_translation hn (short_orders hn (fun _ => 1))
    S.vertical.2.2.1 S.vertical.2.2.2 0
  rw [zero_sub,mul_zero,Prod.mk_zero_zero,zero_add] at a b
  rw [← order_sum,← order_sum,L.complement,S.complement]
  exact ⟨a,b⟩
end

section
/-! I, §7.2. Orders of each symmetric column at both pairs of branches. -/
open EPI.FastChain (LongModel ShortModel)
open Cusp (systemClass fast)
variable {n : ℕ} {m : Ten → ℤ} {z μ' : ℤ} {lam v₀ : ℚ}
    (L : LongModel n (m ∘ Slots.positions) z lam)
    (S : ShortModel n (m ∘ Slots.positions) μ' v₀)
open EPI.FastChain (inner change)
open EPI.FastChain (Pole.paired)

def column_order (r : ℕ) (z : ℤ × ℤ) (a b : ℕ → ℤ) (N j : ℕ) : ℤ × ℤ :=
  z + ((N:ℤ)-j) • chain_orders r a + (j:ℤ) • chain_orders r b

theorem column_formula (r : ℕ) (z : ℤ × ℤ) (d a b : ℕ → ℤ) (N j : ℕ) :
    column_order r (z + chain_orders r d) a b N j =
      z + chain_orders r (EPI.FastChain.col d a b N j) := by
  ext <;> simp only [column_order,chain_orders,EPI.FastChain.col,
    EPI.FastChain.left_add,EPI.FastChain.right_add,EPI.FastChain.left_smul,
    EPI.FastChain.right_smul,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,add_assoc]

theorem column_axes (hn : 0 < n) (E : ℤ) (N j : ℕ) :
    let a := scalar_orders L S E
    column_order (EPI.FastChain.inner 15 n)
        (paired_orders (16*n) (longWeight n) m (a 0) (a 1)) L.first L.second N j =
      chain_orders (EPI.FastChain.inner 15 n) (L.degree N j) ∧
    column_order (EPI.FastChain.inner 5 n)
        (paired_orders (6*n) (shortWeight n) m (a 2) (a 3)) S.first S.second N j =
      (0,((6*n : ℕ) : ℤ)*E) + chain_orders (EPI.FastChain.inner 5 n) (S.degree N j) := by
  obtain ⟨x,y⟩ := scalar_axis_orders L S hn E
  intro a
  unfold a
  rw [x,y,column_formula]
  constructor
  · have z := column_formula (EPI.FastChain.inner 15 n) 0
      (stretch 15 n (EPI.FastChain.change (bigLoop (m ∘ Slots.positions)) L.sc)) L.first L.second N j
    rw [zero_add,zero_add] at z
    exact z
  rfl
end

section
/-! I, §7.2. The exact four integers expected by the rank argument. -/
open EPI.FastChain (LongModel ShortModel)
open Cusp (systemClass fast)
variable {n : ℕ} {m : Ten → ℤ} {z μ' : ℤ} {lam v₀ : ℚ}
    (L : LongModel n (m ∘ Slots.positions) z lam)
    (S : ShortModel n (m ∘ Slots.positions) μ' v₀)
open EPI.FastChain (inner change)
open EPI.FastChain (Pole.paired)

/-- Exactly the exponents in the four Laurent expansions tested by
`FirstRank.FourEnds`. The second column on a pair uses the opposite
index. The ordinary degree occurs only at the fourth end. -/
theorem column_rank_input (hn : 0 < n) (E : ℤ) {N j : ℕ} (hj : j ≤ N) :
    let a := scalar_orders L S E
    let B := EPI.FastChain.Pole.paired N (EPI.FastChain.inner 15 n) (EPI.FastChain.inner 5 n)
      (L.degree N) (S.degree N)
    column_order (EPI.FastChain.inner 15 n)
        (paired_orders (16*n) (longWeight n) m (a 0) (a 1)) L.first L.second N j =
      (B.left 0 j, B.left 1 (N-j)) ∧
    column_order (EPI.FastChain.inner 5 n)
        (paired_orders (6*n) (shortWeight n) m (a 2) (a 3)) S.first S.second N j =
      (B.left 2 j, (B.index 2 : ℤ)*E + B.last (N-j)) := by
  obtain ⟨u,v⟩ := column_axes L S hn E N j
  intro a B
  unfold a B
  rw [u,v]
  have t := (EPI.FastChain.inner_succ 5 hn).trans (Nat.mul_comm n 6)
  simp [EPI.FastChain.Pole.paired,chain_orders,Nat.sub_sub_self hj,t]
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
