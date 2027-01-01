import EPIPaperICommonFastModelRamifiedLines

/-! I, §7.2. Both axis orders from the geometric graphs. Identify the four integral changes of frame in the original marking and compute their sums. -/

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
/-! I, §7.2. Convert the two orders of each actual equation to endpoint contributions. -/
open EPI.FastChain (left right total inner)
open Finset
open EPI.FastChain.Thickness (longRoute shortRoute)
variable {k n : ℕ}

/-- Orders of the graph equation on its two special axes. For a
unit graph both orders are zero. -/
def initialOrder (m j : ℕ) : ℕ := if j = 0 then 0 else m-j

theorem initialOrder_mul (hk : 0 < k) (i : Fin n) :
    initialOrder ((n+1)*k) ((i.val+1)*k) = (n-i.val)*k := by
  rw [initialOrder,ite_eq_right (Nat.mul_pos (Nat.succ_pos _) hk).ne',
    ← Nat.sub_mul,Nat.add_sub_add_right]

open scoped Fin.CommRing in
theorem longValue (m : Ten → ℤ) (i : Fin 15) :
    vertexValue m (atSlot (.inl i)) = bigLoop (m ∘ Slots.positions) i.val := by
  change vertexValue m (longVertices (Nat.cast (i.val+1))) = _
  rw [show i.val+1 = i.succ.val from rfl,Fin.cast_val_eq_self]
  exact on_long m _ i.isLt

open scoped Fin.CommRing in
theorem shortValue (m : Ten → ℤ) (i : Fin 5) :
    vertexValue m (atSlot (.inr i)) = smallLoop (m ∘ Slots.positions) i.val := by
  change vertexValue m (shortVertices (Nat.cast (i.val+1))) = _
  rw [show i.val+1 = i.succ.val from rfl,Fin.cast_val_eq_self]
  exact on_short m _ i.isLt

def contribution (f : Slot → ℕ) (m : Ten → ℤ) :=
  ∑ i, (f i : ℤ) * vertexValue m (atSlot i)

theorem right_sum (k : ℕ) (d : ℕ → ℤ) :
    (∑ i : Fin n, (((i.val+1)*k : ℕ) : ℤ) * d i.val) = k*right n d := by
  rw [EPI.FastChain.right,← Fin.sum_univ_eq_sum_range,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  ring

theorem left_sum (hk : 0 < k) (d : ℕ → ℤ) :
    (∑ i : Fin n, (initialOrder ((n+1)*k) ((i.val+1)*k) : ℤ) * d i.val) =
      k*left n d := by
  rw [EPI.FastChain.left,← Fin.sum_univ_eq_sum_range,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [initialOrder_mul hk i,Nat.cast_mul,Nat.cast_sub i.isLt.le]
  ring
end

section
/-! I, §7.2. Both axes at both nodes in the original geometric order. -/
open EPI.FastChain (left right total inner)
open Finset
open EPI.FastChain.Thickness (longRoute shortRoute)
variable {k n : ℕ}

theorem long_orders (hk : 0 < k) (m : Ten → ℤ) :
    contribution (initialOrder (16*k) ∘ longWeight k) m =
      k*left 15 (bigLoop (m ∘ Slots.positions)) ∧
    contribution (longWeight k) m = k*right 15 (bigLoop (m ∘ Slots.positions)) := by
  have u : initialOrder (16*k) 0 = 0 := by rw [initialOrder,ite_eq_left rfl]
  constructor
  · simp only [contribution,Fintype.sum_sum_type,Function.comp_apply,longWeight,
      Sum.elim_inl,Sum.elim_inr,u,Nat.cast_zero,zero_mul,sum_const_zero,add_zero,longValue]
    exact left_sum (n:=15) hk _
  simp only [contribution,Fintype.sum_sum_type,longWeight,Sum.elim_inl,Sum.elim_inr,
    Nat.cast_zero,zero_mul,sum_const_zero,add_zero,longValue]
  exact right_sum (n:=15) k _

theorem short_orders (hk : 0 < k) (m : Ten → ℤ) :
    contribution (initialOrder (6*k) ∘ shortWeight k) m =
      k*left 5 (smallLoop (m ∘ Slots.positions)) ∧
    contribution (shortWeight k) m = k*right 5 (smallLoop (m ∘ Slots.positions)) := by
  have u : initialOrder (6*k) 0 = 0 := by rw [initialOrder,ite_eq_left rfl]
  constructor
  · simp only [contribution,Fintype.sum_sum_type,Function.comp_apply,shortWeight,
      Sum.elim_inl,Sum.elim_inr,u,Nat.cast_zero,zero_mul,sum_const_zero,zero_add,shortValue]
    exact left_sum (n:=5) hk _
  simp only [contribution,Fintype.sum_sum_type,shortWeight,Sum.elim_inl,Sum.elim_inr,
    Nat.cast_zero,zero_mul,sum_const_zero,zero_add,shortValue]
  exact right_sum (n:=5) k _
end

section
/-! I, §7.2. Integral changes of frame on the normalization for the two branches of any chain. -/
open EPI.FastChain (left right total inner)
open Finset
open EPI.FastChain.Thickness (longRoute shortRoute)
variable {k n : ℕ}
open EPI.FastChain (subdivide inner_succ change left_change right_change)

/-- The integer shifts are precisely the two adjacent vertical
coefficients, including for signed multiplicities. -/
theorem translated (hk : 0 < k) {m : Ten → ℤ} {f : Slot → ℕ} {l : ℕ → ℤ}
    (h : contribution (initialOrder ((n+1)*k) ∘ f) m = k*left n l ∧
      contribution f m = k*right n l)
    {c : ℕ → ℤ} (a : c 0 = 0) (b : c (n+1) = 0) :
    contribution (initialOrder ((n+1)*k) ∘ f) m - (((n+1)*k : ℕ) : ℤ)*c 1 =
      EPI.FastChain.left (EPI.FastChain.inner n k) (stretch n k (EPI.FastChain.change l c)) ∧
    contribution f m - (((n+1)*k : ℕ) : ℤ)*c n =
      EPI.FastChain.right (EPI.FastChain.inner n k) (stretch n k (EPI.FastChain.change l c)) := by
  obtain ⟨e,s⟩ := subdivide hk (inner_succ n hk) (EPI.FastChain.change l c)
  rw [e,s,h.1,h.2,left_change n l c a,right_change n l c a b,b]
  push_cast
  constructor <;> ring

theorem translate_total (d c : ℕ → ℤ) (a : c 0 = 0) (b : c (n+1) = 0) :
    total n d = total n (EPI.FastChain.change d c) + c 1 + c n := by
  have e := EPI.FastChain.total_delta n c
  rw [a,b] at e
  simp only [EPI.FastChain.total,EPI.FastChain.change,sum_add_distrib]
  unfold EPI.FastChain.total at e
  omega
end

section
/-! I, §7.2. Sums of the four integer changes of frame for the two prescribed line bundles. -/
open EPI.FastChain (left right total inner)
open Finset
open EPI.FastChain.Thickness (longRoute shortRoute)
variable {k n : ℕ}
open EPI.FastChain (subdivide inner_succ change left_change right_change)
open EPI.FastChain (Ends Model LongModel ShortModel)
variable {d₀ : ℕ → ℤ} {x₀ x₁ : ℚ} {k₀ : ℤ}

theorem order_budget (hk : 0 < k) {c : ℕ → ℤ} (a : c 0 = 0) (b : c (n+1) = 0)
    (t : Ends (EPI.FastChain.inner n k) (stretch n k (EPI.FastChain.change d₀ c)) x₀ x₁)
    (h : x₀+x₁ = k₀) : total n d₀ = k₀ + c 1 + c n := by
  have p := t.sum.trans h
  have e : total (EPI.FastChain.inner n k) (stretch n k (EPI.FastChain.change d₀ c)) =
      total n (EPI.FastChain.change d₀ c) := by
    simpa only [EPI.FastChain.total,one_mul] using
      (EPI.FastChain.stretched (f:=fun _ => 1) (d:=EPI.FastChain.change d₀ c) hk (inner_succ n hk))
  rw [e] at p
  rw [translate_total d₀ c a b,Int.cast_injective (α:=ℚ) p]

theorem two_budgets (hk : 0 < k) {m : Ten → ℤ} {b μ : ℤ} {l v : ℚ}
    (L : LongModel k m b l) (S : ShortModel k m μ v) :
    total 15 (bigLoop m) + total 5 (smallLoop m) =
      L.sc 1 + L.sc 15 + S.sc 1 + S.sc 5 ∧
    total 15 (bigLoop (fun _ => 1)) + total 5 (smallLoop (fun _ => 1)) =
      9 + (L.det 1 + L.det 15 + S.det 1 + S.det 5) := by
  obtain ⟨a,b,p,q⟩ := L.vertical
  obtain ⟨c,d,r,s⟩ := S.vertical
  constructor
  · rw [order_budget (k₀:=0) hk a b L.scalar (by push_cast; ring),
      order_budget (k₀:=0) hk c d S.scalar (by push_cast; ring)]
    ring
  rw [order_budget (k₀:=0) hk p q L.determinant (by push_cast; ring),
    order_budget (k₀:=9) hk r s S.determinant (by push_cast; ring)]
  ring
end

section
/-! I, §7.2. The total removed degree is the sum over the nine old exceptional curves in the original labels. -/
open EPI.FastChain (left right total inner)
open Finset
open EPI.FastChain.Thickness (longRoute shortRoute)
variable {k n : ℕ}
open EPI.FastChain (subdivide inner_succ change left_change right_change)
open EPI.FastChain (Ends Model LongModel ShortModel)
variable {d₀ : ℕ → ℤ} {x₀ x₁ : ℚ} {k₀ : ℤ}
open Cusp (systemClass fast)

theorem total_twice (n r : ℕ) (e : r+1=2*(n+1)) (d : ℕ → ℤ) :
    total r (stretch n 2 d) = ∑ i : Fin n, d i.val := by
  rw [Fin.sum_univ_eq_sum_range]
  simpa only [EPI.FastChain.total,one_mul] using
    EPI.FastChain.stretched (f:=fun _ => 1) (d:=d) (by decide : 0 < 2) e

theorem loops_sum (m : Ten → ℤ) :
    total 15 (bigLoop m) + total 5 (smallLoop m) = (∑ i, m i) - m 0 := by
  rw [bigLoop,smallLoop,total_twice 7 15 rfl,total_twice 2 5 rfl]
  have a : (∑ i : Fin 7, along m i.val) + ∑ i : Fin 2, across m i.val =
      ∑ i : Fin 9, m i.succ := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,add_assoc]
    rfl
  rw [a]
  change _ = (∑ i : Fin (9+1), m i) - m 0
  rw [Fin.sum_univ_succ m,add_sub_cancel_left]

theorem oriented_sum (m : Ten → ℤ) :
    total 15 (bigLoop (m ∘ Slots.positions)) + total 5 (smallLoop (m ∘ Slots.positions)) =
      (∑ i, m i) - m 0 := by
  rw [loops_sum]
  exact congrArg (· - m 0) (Equiv.sum_comp Slots.positions m)

theorem nine_internal :
    total 15 (bigLoop (fun _ => 1)) + total 5 (smallLoop (fun _ => 1)) = 9 := by
  rw [loops_sum]
  norm_num [Ten]
end

section
/-! I, §7.2. The four shifts leave the full scalar degree on the ordinary normalization and zero determinant degree there. -/
open EPI.FastChain (left right total inner)
open Finset
open EPI.FastChain.Thickness (longRoute shortRoute)
variable {k n : ℕ}
open EPI.FastChain (subdivide inner_succ change left_change right_change)
open EPI.FastChain (Ends Model LongModel ShortModel)
variable {d₀ : ℕ → ℤ} {x₀ x₁ : ℚ} {k₀ : ℤ}
open Cusp (systemClass fast)

/-- The root contribution plus all the horizontal corrections is the
actual scalar degree on the smooth fast curve. -/
theorem scalar_account (D : Div) :
    pair (systemClass 1 1 0) (oldClass D) +
      (total 15 (bigLoop ((oldClass D).2 ∘ Slots.positions)) +
        total 5 (smallLoop ((oldClass D).2 ∘ Slots.positions))) = pair D fast := by
  rw [oriented_sum]
  simp [oldClass,k_formula,pair,fast,systemClass,canonical,Ten,Fin.sum_univ_succ]
  ring

theorem shift_sum (D : Div) (hk : 0 < k) {z μ : ℤ} {l v : ℚ}
    (L : LongModel k ((oldClass D).2 ∘ Slots.positions) z l)
    (S : ShortModel k ((oldClass D).2 ∘ Slots.positions) μ v) :
    pair (systemClass 1 1 0) (oldClass D) + (L.sc 1 + L.sc 15 + S.sc 1 + S.sc 5) =
      pair D fast ∧ L.det 1 + L.det 15 + S.det 1 + S.det 5 = 0 := by
  obtain ⟨a,b⟩ := two_budgets hk L S
  rw [nine_internal] at b
  rw [← a,scalar_account]
  exact ⟨rfl,by omega⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
