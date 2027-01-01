import EPIPaperICommonWindowAutomaticHypotheses
import EPIPaperICommonFastRankProposition093

/-! I, §6. The jet orders and prescribed short slots in the original variables. -/

namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open EPI.Mixed EPI.Elliptic SmoothingWithArcs Cusp FastCurve
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open Finset Module
universe u
variable {D : Div} {P : Powers} {z : ℚ}

section
/-! Specify the two short slots in order without changing the window or Euler loss. -/
open EPI.Incidence.Coble.Normal

/-- Permute the marks from the original order to the order
carried by the fixed geometric family. -/
def relabeled (D : Div) (σ : Equiv.Perm Ten) : Div := (D.1, D.2 ∘ σ)

theorem same_degree (D : Div) (σ : Equiv.Perm Ten) (h : σ 0 = 0) :
    pair (relabeled D σ) fast = pair D fast := by
  have t : ∀ i : Ten, fast.2 i = if i = 0 then 23 else 21 := by decide +kernel
  unfold pair
  congr 1
  apply Fintype.sum_equiv σ
  intro i
  have a : σ i = 0 ↔ i = 0 := by rw [← h,σ.injective.eq_iff,h]
  simp [relabeled,t,a]

theorem original_slots (D : Div) {j k : Ten} (a : j ≠ 0) (b : k ≠ 0) (c : k ≠ j) :
    ∃ σ : Equiv.Perm Ten, σ 0 = 0 ∧ σ (Slots.positions 8) = j ∧ σ (Slots.positions 9) = k ∧
      4 ∣ Slots.long ((oldClass (relabeled D σ)).2 ∘ Slots.positions) := by
  obtain ⟨τ,d,e,f,g⟩ := Slots.prescribed D.2 a b c
  let σ := Slots.positions.symm.trans τ
  have w (i : Ten) : σ (Slots.positions i) = τ i := by simp [σ]
  refine ⟨σ,(w 0).trans d,(w 8).trans e,(w 9).trans f,?_⟩
  have u : (oldClass (relabeled D σ)).2 ∘ Slots.positions =
      fun i => D.2 (τ i) - 2 * Kdot (relabeled D σ) := by
    ext i
    simp [oldClass,canonical,sub_eq_add_neg,relabeled,w]
  rw [u]
  exact g _

theorem preserve_window (σ : Equiv.Perm Ten) (h : σ 0 = 0) (w : EPI.Mixed.Window D P z) :
    EPI.Mixed.Window (relabeled D σ) P z ∧ jetLoss (relabeled D σ) P z = jetLoss D P z := by
  unfold EPI.Mixed.Window EPI.Mixed.Data.nominal EPI.Mixed.numbers jetLoss fastLoss
  simp only [same_degree D σ h]
  exact ⟨w,trivial⟩
end

section
/-! Align both jet-order conventions and the written expression for the loss. -/
/-- The indexing of both sets of jets, including integral floors.
There are h quotient factors and ℓ distinguished factors. -/
theorem jet_index (t : 0 < z) (b : 0 ≤ P.b) {ε ℓ : ℕ} (d : ε+ℓ ≤ P.a.toNat) :
    (order z.den z.num.toNat P.a.toNat P.b.toNat (P.a.toNat-ε-ℓ) : ℤ) =
      max 0 (P.b - ⌊1/(z:ℝ)*((ℓ:ℝ)+ε)⌋) := by
  have y : (z.num.toNat:ℝ)/z.den = (z:ℝ) := by
    rw [Rat.cast_def,← Int.cast_natCast,Int.toNat_of_nonneg (Rat.num_pos.mpr t).le]
  have h := Int.toNat_of_nonneg b
  rw [max_comm,← Int.toNat_eq_max,← y,one_div_div,div_mul_eq_mul_div,
    show (z.den:ℝ)*(ℓ+ε) = ((z.den*(ℓ+ε):ℕ):ℝ) by push_cast; rfl,
    Int.floor_div_natCast,Int.floor_natCast,← Int.natCast_div]
  unfold order
  rw [show P.a.toNat - (P.a.toNat-ε-ℓ) = ℓ+ε by omega]
  omega

/-- The manuscript loss, with the factor two cleared before summation. -/
theorem original_loss (b : 0 ≤ P.b) (D : Div) (z : ℚ) :
    2*jetLoss D P z =
      2*(∑ ℓ ∈ range P.a.toNat, max 0 (P.b - ⌊1/(z:ℝ)*((ℓ:ℝ)+1)⌋)) -
        P.a*(2*(pair D fast-1)+9*(P.a-1)) := by
  unfold jetLoss
  rw [loss_fast]
  simp only [lengths,Int.toNat_eq_max,Int.toNat_of_nonneg b,max_comm]
  ring
end

section
/-! Paper I, Proposition 6.1 allowing prescribed marks in both short slots. -/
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
open IsLocalRing

/-- The same central geometry works with any two of the nine
nondistinguished marks in the short slots in their prescribed order.
Only the labels of the multiplicities are reassigned. -/
theorem MarkedRows.short_pair (H : LocalModel e v f s Q T)
    (n : μ ≠ 0) (c : Classified V Q y W) (g : FullPair (s:=s) (μ:=μ) Q V W)
    (hd : Nonnegative D) {j k : Ten} (x : j ≠ 0) (y : k ≠ 0) (u : k ≠ j) :
    ∃ σ : Equiv.Perm Ten, σ 0 = 0 ∧ σ (Slots.positions 8) = j ∧ σ (Slots.positions 9) = k ∧
      4 ∣ Slots.long ((oldClass (relabeled D σ)).2 ∘ Slots.positions) ∧
      ∀ (P : Powers) (z : ℚ), 2 ≤ P.a → 2 ≤ P.b → 2 ∣ P.a → EPI.Mixed.Window D P z →
        jetLoss (relabeled D σ) P z = jetLoss D P z ∧
        ∀ L : Submodule (Geometric K) (A.fastH (relabeled D σ) P),
          GeneralRows (Geometric K) (conormalBundle A.C.cartier) (fun R => A.transverse R L z) := by
  obtain ⟨σ,d,a,b,h⟩ := original_slots D x y u
  refine ⟨σ,d,a,b,h,?_⟩
  intro P z t r q w
  obtain ⟨w₁,i⟩ := preserve_window σ d w
  have m : Nonnegative (relabeled D σ) := ⟨hd.1,fun j => hd.2 (σ j)⟩
  exact ⟨i,A.proposition_6_1 H n c g m t r q w₁ h⟩
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
