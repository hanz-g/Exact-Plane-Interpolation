import EPIPaperICommonWideDual
import EPIPaperICommonApplicationMixedRotation

/-! Prescribed short slots, their actual phase and the fast defect for the full nominal window -/

namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open EPI.Mixed EPI.Elliptic SmoothingWithArcs Cusp FastCurve
open EPI.Moment EPI.Moment.Rotation
open EPI.Tail (U root_bounds floorSum)
open EPI.Tail.Middle (admissible)
open Filter Topology Module Finset
universe u
variable {D : Div} {P : Powers} {z : ℚ} {K : Type u} [Field K]
variable {v : Ten → K × K} {m : ℝ}
open EPI.Moment.Rotation.Wide


section
/-! Retain the actual fourth phase for any prescribed ordered pair of old markings -/
def fourth (D : Div) (σ : Equiv.Perm Ten) : ℝ :=
  (Slots.short ((oldClass D).2 ∘ σ):ℝ)/3

def firstPair (D : Div) (σ : Equiv.Perm Ten) :=
  (Slots.long ((oldClass D).2 ∘ σ) / 4) % 2

def slotProblem (D : Div) (P : Powers) (z : ℚ) (σ : Equiv.Perm Ten) :=
  { fastProblem D P z with ν := firstPair D σ }

theorem slot_lifts (D : Div) {j k : Ten} (a : j ≠ 0) (b : k ≠ 0) (c : k ≠ j) :
    ∃ σ : Equiv.Perm Ten, σ 0 = 0 ∧ σ 8 = j ∧ σ 9 = k ∧
      (firstPair D σ = 0 ∨ firstPair D σ = 1) ∧
      8 ∣ Slots.long ((oldClass D).2 ∘ σ) - 4*firstPair D σ ∧
      fourth D σ = (((oldClass D).2 j:ℝ)+2*((oldClass D).2 k:ℝ))/3 := by
  obtain ⟨σ,e,f,g,h⟩ := Slots.prescribed D.2 a b c
  have t : (oldClass D).2 ∘ σ = fun i => D.2 (σ i) - 2 * Kdot D := by
    ext i
    simp [oldClass,canonical,sub_eq_add_neg]
  refine ⟨σ,e,f,g,?_,?_,?_⟩
  · unfold firstPair; omega
  · unfold firstPair
    rw [t]
    have := h (2*Kdot D)
    omega
  simp [fourth,Slots.short,f,g]

theorem slot_window (h : Contact P z) (e : 2 ∣ P.a) (w : EPI.Mixed.Window D P z)
    (σ : Equiv.Perm Ten) : Wide.Window (slotProblem D P z σ) 0.84 := by
  obtain ⟨i,j,k⟩ := nominal_problem h D
  have a : 2 ≤ P.a.toNat := by have := h.left; omega
  have b : 2 ∣ P.a.toNat := by have := h.left; omega
  unfold EPI.Mixed.Window at w
  rw [← i,← j,← k] at w
  exact ⟨a,b,w.1,⟨w.2.1,w.2.2.1⟩,w.2.2.2.1,w.2.2.2.2,by norm_num⟩
end

section
/-! Recover the fast defect and each Taylor order for any slot permutation -/
theorem slot_admissible (h : Contact P z) (e : 2 ∣ P.a) :
    admissible P.a.toNat P.b.toNat z.num.natAbs z.den := by
  have i : 2 ≤ P.a.toNat := by have := h.left; omega
  have j : 2 ∣ P.a.toNat := by have := h.left; omega
  have k : 2 ≤ P.b.toNat := by have := h.right; omega
  have w := h.high
  have v : 0 < (z.den:ℝ) := by have := z.den_pos; positivity
  have u := And.intro h.lower h.upper
  have g : (P.a.toNat:ℝ)/2 < (z:ℝ)*P.b.toNat ∧ (z:ℝ)*P.b.toNat < (P.a.toNat:ℝ)-1 := by
    have am := h.left
    have bm := h.right
    rw [← Int.cast_natCast,← Int.cast_natCast (R:=ℝ) P.b.toNat,
      Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]
    exact ⟨h.mid,h.gap⟩
  have t := reduced_speed (show 0 < (z:ℝ) by linarith only [u.1])
  rw [← t,EPI.Tail.Middle.cast_speed] at u g
  rw [lt_div_iff₀ v,div_lt_iff₀ v] at u
  rw [div_mul_eq_mul_div,lt_div_iff₀ v,div_lt_iff₀ v] at g
  refine ⟨i,j,k,w,z.reduced,?_,?_,?_,?_⟩
  · exact_mod_cast (show (z.den:ℝ) < 3*z.num.natAbs by linarith only [u.1])
  · exact_mod_cast (show 2*(z.num.natAbs:ℝ) < z.den by linarith only [u.2])
  · exact_mod_cast (show (P.a.toNat:ℝ)*z.den < 2*z.num.natAbs*(P.b.toNat:ℝ) by linarith only [g.1])
  have y : 2*(z.num.natAbs:ℝ)*P.b.toNat < 2*((P.a.toNat:ℝ)-1)*z.den := by linarith only [g.2]
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub (by omega : 1 ≤ P.a.toNat)] at y
  exact_mod_cast y

variable {σ : Equiv.Perm Ten} {w : Wide.Window (slotProblem D P z σ) 0.84}
  {θ : ℝ} {μ : ℤ}

theorem slot_length (c : Placement w θ) (μ : ℤ)
    (h : Contact P z) (i : ℕ) (k : i < P.a.toNat) :
    (c.series μ).q i = order z.den z.num.toNat P.a.toNat P.b.toNat (P.a.toNat-1-i) := by
  rw [c.length]
  change lengths P.b.toNat z i = _
  unfold lengths
  rw [← h.numerator.2,one_div_div,div_mul_eq_mul_div,
    show (z.den:ℝ)*(i+1) = ((z.den*(i+1):ℕ):ℝ) by push_cast; rfl,
    Int.floor_div_natCast,Int.floor_natCast,← Int.natCast_div,Int.toNat_sub]
  unfold order
  rw [show P.a.toNat - (P.a.toNat-1-i) = i+1 by omega]

theorem slot_index (c : Placement w θ) (l : Lift μ) (y : Contact P z) (e : 2 ∣ P.a) :
    (c.series μ).index = -fastNeed D P z := by
  have h := c.index l (slot_admissible y e)
  change 2*(c.series μ).index = (P.a.toNat:ℤ)*(2*pair D fast+9*(P.a.toNat:ℤ)-11) -
    2*floorSum P.b.toNat z at h
  rw [Int.toNat_of_nonneg (by have := y.left; omega),
    Int.toNat_of_nonneg (by have := y.right; omega)] at h
  rw [fastNeed]
  linarith only [h,loss_fast D P.a (floorSum P.b z)]
end

section
/-! Both normalization tests for arbitrary multiplicities and prescribed short slots on the full window -/
/-- A numerical model for the original powers, with no asymptotic cone hypothesis. -/
def Tested (D : Div) (P : Powers) (z : ℚ) (σ : Equiv.Perm Ten) :=
  ∃ (w : Wide.Window (slotProblem D P z σ) 0.84)
    (c : Placement w (fourth D σ)) (μ : ℤ), Lift μ ∧
    0 < w.width (fourth D σ) ∧ FixedBox w (fourth D σ) μ (c.series μ) ∧
    (∀ i, i < P.a.toNat → (c.series μ).q i =
      order z.den z.num.toNat P.a.toNat P.b.toNat (P.a.toNat-1-i)) ∧
    (∀ i : Fin P.a.toNat, (c.series μ).R i ≤ EPI.Moment.ordered P.a.toNat (c.series μ).capacityLevel i ∧
      EPI.Moment.ordered P.a.toNat (c.series μ).capacityLevel i ≤ (c.series μ).R i + 1) ∧
    ∀ (K : Type u) [Field K] [CharZero K] (x : Fin 3 → K), (∀ j, x j ≠ 0) →
      Function.Injective ((c.series μ).jets x (pair D fast)) ∧
      Function.Surjective ((c.series μ).jets x (pair D fast+1)) ∧
      (finrank K (LinearMap.ker ((c.series μ).jets x (pair D fast+1))):ℤ)
        = P.a-fastNeed D P z

theorem tested (h : Contact P z) (e : 2 ∣ P.a) (y : EPI.Mixed.Window D P z)
    (σ : Equiv.Perm Ten) : Tested.{u} D P z σ := by
  let w := slot_window h e y σ
  obtain ⟨p,μ,b,t,g,f,r⟩ := w.dual.{u} (fourth D σ)
  refine ⟨w,p,μ,b,t,g,slot_length p μ h,f,?_⟩
  intro K _ _ x a
  obtain ⟨i,s,k⟩ := r K x a
  refine ⟨i,s,k.trans ?_⟩
  change (P.a.toNat:ℤ)+(p.series μ).index = _
  rw [slot_index p b h e,Int.toNat_of_nonneg (by have := h.left; omega)]
  rfl

theorem prescribed_ranks (h : Contact P z) (e : 2 ∣ P.a) (y : EPI.Mixed.Window D P z)
    {j k : Ten} (a : j ≠ 0) (b : k ≠ 0) (c : k ≠ j) :
    ∃ σ : Equiv.Perm Ten, σ 0 = 0 ∧ σ 8 = j ∧ σ 9 = k ∧
      (firstPair D σ = 0 ∨ firstPair D σ = 1) ∧
      8 ∣ Slots.long ((oldClass D).2 ∘ σ) - 4*firstPair D σ ∧
      fourth D σ = (((oldClass D).2 j:ℝ)+2*((oldClass D).2 k:ℝ))/3 ∧
      Tested.{u} D P z σ := by
  obtain ⟨σ,d,f,g,i,l,m⟩ := slot_lifts D a b c
  exact ⟨σ,d,f,g,i,l,m,tested h e y σ⟩
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
