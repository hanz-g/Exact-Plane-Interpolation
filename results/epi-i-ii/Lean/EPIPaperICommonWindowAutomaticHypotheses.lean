import EPIPaperICommonChainPrescribedRanks
import EPIPaperICommonUnpointedAtClass
import EPIPaperICommonFastModelOnTheChosenPair

/-! I, §§6, 8. The common ordering counts the loss. Both numerical hypotheses of Proposition 6.1 follow from the window, and the pair of upper bounds needs no slow speed assumption. -/

namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open EPI.Mixed EPI.Elliptic SmoothingWithArcs Cusp FastCurve
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open Finset Module
universe u
variable {D : Div} {P : Powers} {z : ℚ} {σ : Equiv.Perm Ten}

section
/-! The jet definition of the fast deficit and the direction length without slow speed assumptions. -/
/-- The loss in §6, measured directly from the fast jet lengths. This
definition also works when one of the multiples of the speed is integral. -/
def jetLoss (D : Div) (P : Powers) (z : ℚ) :=
  fastLoss D P.a (∑ i ∈ range P.a.toNat, (lengths P.b.toNat z i : ℤ))

theorem fast_window (a : 2 ≤ P.a) (b : 2 ≤ P.b) (e : 2 ∣ P.a)
    (w : EPI.Mixed.Window D P z) (σ : Equiv.Perm Ten) :
    Wide.Window (slotProblem D P z σ) 0.84 := by
  have ha : (P.a.toNat:ℝ) = P.a := by rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  have hb : (P.b.toNat:ℝ) = P.b := by rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  have k : (slotProblem D P z σ).base = P.ratio := by
    change (P.b.toNat:ℝ)/P.a.toNat = (P.b:ℝ)/P.a
    rw [ha,hb]
  have t : (slotProblem D P z σ).δ P.ratio = (EPI.Mixed.numbers D).nominal P z := by
    change (pair D fast:ℝ)+(9-P.ratio+(P.ratio-z*P.ratio^2))*((P.a.toNat-1:ℕ):ℝ)/2 =
      (pair D fast:ℝ)+(9-z*P.ratio^2)*((P.a:ℝ)-1)/2
    rw [Nat.cast_sub (by omega : 1 ≤ P.a.toNat),ha,Nat.cast_one]
    ring
  refine ⟨show 2 ≤ P.a.toNat by omega,show 2 ∣ P.a.toNat by omega,?_,?_,?_,?_,by norm_num⟩
  · rw [k]; exact w.1
  · rw [k]; exact ⟨w.2.1,w.2.2.1⟩
  · rw [k]; exact w.2.2.2.1
  · rw [k,t]; exact w.2.2.2.2

theorem window_step (w : EPI.Mixed.Window D P z) : z.den < 3*z.num.toNat := by
  have u : 0 < P.ratio := by linarith only [w.1]
  have h : P.ratio ≤ 2.472 := by linarith only [w.2.1,w.2.2.2.1]
  have m : 1/3 < (z:ℝ) := by
    apply (mul_lt_mul_iff_left₀ (pow_pos u 2)).mp
    have s := w.2.2.1
    unfold slack at s
    linarith only [s,w.1,mul_le_mul_of_nonneg_right h u.le]
  have v := Rat.num_pos.mpr (show 0 < z by exact_mod_cast (show 0 < (z:ℝ) by linarith only [m]))
  have y : (z.num.toNat:ℝ)/z.den = (z:ℝ) := by
    rw [Rat.cast_def,← Int.cast_natCast,Int.toNat_of_nonneg v.le]
  rw [← y,div_lt_div_iff₀ (by norm_num : (0:ℝ)<3) (by exact_mod_cast z.den_pos),
    one_mul,mul_comm] at m
  exact_mod_cast m
end

section
/-! The common normalization tests on both loops, including integral multiples of the speed. -/
open EPI.FastChain (theta in_box)
variable {w : Wide.Window (slotProblem D P z σ) 0.84} {θ : ℝ} {μ : ℤ}

/-- The sum over the fast columns has no coprimality or gap hypothesis. -/
theorem direct_index (a : 2 ≤ P.a) (c : Placement w θ) (h : Lift μ) :
    (c.series μ).index = -jetLoss D P z := by
  have u := (c.coherent h).index_double
  rw [c.length] at u
  change 2*(c.series μ).index = (P.a.toNat:ℤ)*(2*pair D fast+9*(P.a.toNat:ℤ)-11) -
    2*∑ i ∈ range P.a.toNat, (lengths P.b.toNat z i:ℤ) at u
  rw [Int.toNat_of_nonneg (by omega)] at u
  unfold jetLoss
  linarith only [u,loss_fast D P.a (∑ i ∈ range P.a.toNat, (lengths P.b.toNat z i:ℤ))]

theorem window_length (c : Placement w θ) (μ : ℤ) (i : ℕ) (h : i < P.a.toNat) :
    (c.series μ).q i = order z.den z.num.toNat P.a.toNat P.b.toNat (P.a.toNat-1-i) := by
  have v := Rat.num_pos.mpr (show 0 < z by exact_mod_cast (show 0 < (z:ℝ) from w.speed_pos))
  have y : (z.num.toNat:ℝ)/z.den = (z:ℝ) := by
    rw [Rat.cast_def,← Int.cast_natCast,Int.toNat_of_nonneg v.le]
  rw [c.length]
  change lengths P.b.toNat z i = _
  unfold lengths
  rw [← y,one_div_div,div_mul_eq_mul_div,
    show (z.den:ℝ)*(i+1) = ((z.den*(i+1):ℕ):ℝ) by push_cast; rfl,
    Int.floor_div_natCast,Int.floor_natCast,← Int.natCast_div,Int.toNat_sub]
  unfold order
  rw [show P.a.toNat - (P.a.toNat-1-i) = i+1 by omega]

/-- The common choice of poles in §8.1 on the two original loops.
The divisibility by four is exactly the condition on the seven long slots. -/
theorem window_chains (a : 2 ≤ P.a) (b : 2 ≤ P.b) (e : 2 ∣ P.a)
    (y : EPI.Mixed.Window D P z)
    (j : 4 ∣ Slots.long ((oldClass D).2 ∘ Slots.positions)) :
    ∃ c : Chains D P z,
    ∀ (k : Type u) [Field k] [CharZero k] (x : Fin 3 → k), (∀ i, x i ≠ 0) →
      Function.Injective ((c.c.series c.μ).jets x (pair D fast)) ∧
      Function.Surjective ((c.c.series c.μ).jets x (pair D fast+1)) ∧
      (finrank k (LinearMap.ker ((c.c.series c.μ).jets x (pair D fast+1))):ℤ)
        = P.a-jetLoss D P z := by
  let w₀ := fast_window a b e y Slots.positions
  obtain ⟨c,m,h,v,f,_,r⟩ := w₀.dual.{u} (fourth D Slots.positions)
  have ht : (EPI.FastChain.theta ((oldClass D).2 ∘ Slots.positions):ℝ) = fourth D Slots.positions := by
    unfold EPI.FastChain.theta fourth
    push_cast
    rfl
  have hj : 8 ∣ Slots.long ((oldClass D).2 ∘ Slots.positions)-4*firstPair D Slots.positions := by
    unfold firstPair
    omega
  obtain ⟨l,s,hl,hl',hs,hs',_,_,_,_,⟨k,hk,A,B,he⟩⟩ := in_box f ht hj v
  refine ⟨⟨w₀,c,m,l,s,h,⟨hl,hl'⟩,⟨hs,hs'⟩,k,hk,A,B,he,window_length c m⟩,?_⟩
  intro K _ _ x hx
  obtain ⟨p,q,t⟩ := r K x hx
  refine ⟨p,q,t.trans ?_⟩
  change (P.a.toNat:ℤ)+(c.series m).index = _
  rw [direct_index a c h,Int.toNat_of_nonneg (by omega)]
  rfl
end

section
/-! Counting unit jumps removes the separate hypothesis on the fast loss. -/
variable {w : Wide.Window (slotProblem D P z σ) 0.84} {θ : ℝ} {μ : ℤ}

/-- Every unit jump in the common ordering accounts for exactly one
condition. No restriction on the loss is used to obtain the ordering. -/
theorem loss_count_jumps (a : 2 ≤ P.a) (c : Placement w θ) (t : Lift μ)
    (g : (c.series μ).Simultaneous) :
    jetLoss D P z = ((univ.filter (fun i : Fin (c.series μ).a =>
      EPI.Moment.ordered (c.series μ).a (c.series μ).capacityLevel i = (c.series μ).R i+1)).card:ℤ) := by
  rw [← neg_inj,← direct_index a c t]
  let u := c.series μ
  change u.index = -((univ.filter (fun i : Fin u.a =>
    EPI.Moment.ordered u.a u.capacityLevel i = u.R i+1)).card:ℤ)
  rw [Series.index,EPI.Moment.balance,sum_sub_distrib,← ordered_sum u.a u.capacityLevel,← sum_sub_distrib]
  rw [← sum_boole,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  have b : u.R i ≤ EPI.Moment.ordered u.a u.capacityLevel i ∧
      EPI.Moment.ordered u.a u.capacityLevel i ≤ u.R i+1 := g.bounds i
  split <;> omega

/-- In the window of §6 the two inequalities on the loss are automatic. -/
theorem window_loss (a : 2 ≤ P.a) (b : 2 ≤ P.b) (e : 2 ∣ P.a)
    (y : EPI.Mixed.Window D P z) : 0 ≤ jetLoss D P z ∧ jetLoss D P z ≤ P.a := by
  have u := fast_window a b e y Slots.positions
  obtain ⟨c⟩ := u.place 0
  obtain ⟨m,t,g⟩ := c.simultaneous
  rw [loss_count_jumps a c t g]
  refine ⟨Int.natCast_nonneg _,?_⟩
  apply (Int.ofNat_le.mpr (card_le_univ _)).trans
  rw [Fintype.card_fin]
  exact (Int.toNat_of_nonneg (by omega : 0 ≤ P.a)).le

/-- Under the additional speed conditions for the linked comparison,
the fast jet definition coincides with the floor sum from §3. -/
theorem jetLoss_eq (t : Contact P z) (e : 2 ∣ P.a) (y : EPI.Mixed.Window D P z) :
    jetLoss D P z = fastNeed D P z := by
  obtain ⟨c⟩ := (slot_window t e y Slots.positions).place 0
  obtain ⟨m,h,_⟩ := c.simultaneous
  exact neg_injective ((direct_index (by have := t.left; omega) c h).symm.trans
    (slot_index c h t e))
end

section
/-! The degree and both endpoints in Proposition 6.1 are forced by the numerical window. -/
/-- In the common window the degree of the last quotient exceeds the
required minimum even before the integrality of the class is used. -/
theorem window_degree (a : 2 ≤ P.a) (w : EPI.Mixed.Window D P z) :
    3.264*(P.a:ℝ)+4.004 < ((pair D fast + 9*P.a - P.b : ℤ):ℝ) := by
  have u : (0:ℝ) < P.a := by exact_mod_cast (show 0 < P.a by omega)
  have t : P.ratio * P.a = (P.b:ℝ) := div_mul_cancel₀ _ u.ne'
  have h : ((pair D fast + 9*P.a - P.b : ℤ):ℝ) =
      (EPI.Mixed.numbers D).nominal P z + (9-P.ratio-slack P z)*((P.a:ℝ)+1)/2 +
        slack P z := by
    push_cast
    change (pair D fast:ℝ)+9*P.a-P.b =
      ((pair D fast:ℝ)+(9-z*P.ratio^2)*((P.a:ℝ)-1)/2) + _ + _
    rw [← t]
    unfold slack
    ring
  rw [h]
  have v : 6.528 ≤ 9-P.ratio-slack P z := by linarith only [w.2.2.2.1]
  linarith only [w.2.1,w.2.2.2.2.1,mul_le_mul_of_nonneg_right v (by positivity : (0:ℝ) ≤ P.a+1)]

/-- Both extra scalar hypotheses in §6.1 follow from the numerical window.
Keep them as separate tests only for speeds outside it. -/
theorem window_hypotheses (a : 2 ≤ P.a) (b : 2 ≤ P.b) (e : 2 ∣ P.a)
    (w : EPI.Mixed.Window D P z) :
    (0 ≤ jetLoss D P z ∧ jetLoss D P z ≤ P.a) ∧ P.a+3 ≤ pair D fast + 9*P.a - P.b := by
  refine ⟨window_loss a b e w,?_⟩
  have g := window_degree a w
  have u : (2:ℝ) ≤ P.a := by exact_mod_cast a
  have h : (P.a:ℝ)+3 ≤ ((pair D fast + 9*P.a - P.b : ℤ):ℝ) := by linarith only [g,u]
  exact_mod_cast h
end

section
/-! Both bounds on the fixed fast curve, up to and including the two endpoints. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open EPI.FastChain.AddPoint EPI.FastChain.Pole
open EPI.FastChain (inner)
open EPI.Incidence.Coble.AlgebraicGerm
open BinaryFrame EPI.Mixed.Effective
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open EPIOneMarkedRees Hartogs ActualSecondGeometry CenterMeet
open EPI.PolynomialJet FastContacts EPI.Incidence.Image
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {Q : Fin 2 → Geometric K} {y : Input → PowerSeries K} {μ : Geometric K}
variable {V : Cover T (μ • s)} {W : Ten → Fin 2 → PowerSeries K}
variable {A : MarkedRows v f s}
open MarkedSlice IntegralSpecialization EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing

/-- Both upper tests on the geometric fast fibre, throughout the window
of Proposition 6.1. No bounds on the loss or the final degree are imposed. -/
theorem MarkedRows.window_bounds (n₀ : μ ≠ 0) (c : Classified V Q y W)
    (f₀ : FullPair (s:=s) (μ:=μ) Q V W) (hd : Nonnegative D)
    (a : 2 ≤ P.a) (b : 2 ≤ P.b) (e₀ : 2 ∣ P.a)
    (w : EPI.Mixed.Window D P z)
    (j : 4 ∣ Slots.long ((oldClass D).2 ∘ Slots.positions)) :
    A.firstAux D P z ∧ A.onePole D P z (jetLoss D P z).toNat := by
  have t := (window_loss a b e₀ w).1
  let _ := Disk.curve_proper A.C
  let _ := A.smoothF
  obtain ⟨C,r⟩ := window_chains.{u} a b e₀ w j
  obtain ⟨k,hk,hch,x,hx,hn,h⟩ :=
    FastModel.varied_degenerates (A:=A) n₀ c f₀ hd (by omega) C
  obtain ⟨p,_,q⟩ := r k x hn
  have ha : 0 < P.a.toNat := by omega
  have test : finrank k (LinearMap.ker ((C.c.series C.μ).jets x (pair D fast+1))) +
      (jetLoss D P z).toNat ≤ P.a.toNat := by omega
  exact Degeneration.varied (r:=C.c.series C.μ)
    (w:=order z.den z.num.toNat P.a.toNat P.b.toNat) (k:=(jetLoss D P z).toNat)
    (l₁:=inner 15 C.k) (l₂:=inner 5 C.k)
    (J:=C.big.degree (P.a.toNat-1)) (B:=C.small.degree (P.a.toNat-1))
    h hx hn (C.rounded ha) (mono_order z.num.toNat z.den P.a.toNat P.b.toNat)
    (order_step (window_step w).le _ _) C.weights ha p test
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
