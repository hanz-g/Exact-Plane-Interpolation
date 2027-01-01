import EPIPaperICommonApplicationPrepared
import EPI.RotationNominal
import EPIEllipticOldRestriction

/-! One rotation for both ranks on the normalization throughout the mixed cone -/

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

section
/-! Recover the scalar character from the old multiplicities of a general marked divisor -/
def longPhase (D : Div) := (Slots.long ((oldClass D).2 ∘ Slots.positions) / 4) % 2

def fastProblem (D : Div) (P : Powers) (z : ℚ) : Problem :=
  ⟨P.a.toNat,P.b.toNat,pair D fast,longPhase D,z⟩

theorem placed_loops (h : Slots.placed D.2) :
    (longPhase D = 0 ∨ longPhase D = 1) ∧
    (8 ∣ Slots.long ((oldClass D).2 ∘ Slots.positions) - 4 * longPhase D) ∧
    (3 ∣ Slots.short ((oldClass D).2 ∘ Slots.positions)) := by
  have t : (oldClass D).2 ∘ Slots.positions =
      fun i => (D.2 ∘ Slots.positions) i - 2 * Kdot D := by
    ext i
    simp [oldClass,canonical,sub_eq_add_neg]
  have k := h (2 * Kdot D)
  unfold longPhase
  rw [t]
  exact ⟨by omega,by omega,k.2⟩

theorem even_power (t : FastData D P z) : 2 ≤ P.a.toNat ∧ 2 ∣ P.a.toNat ∧ 2 ≤ P.b.toNat := by
  have := t.even
  have := t.contact.left
  have := t.contact.right
  omega
end

section
/-! The nonuniform cone lies inside the narrow bracket of the rotation theorem -/
theorem nominal_problem (h : Contact P z) (D : Div) :
    (fastProblem D P z).base = P.ratio ∧
    (fastProblem D P z).σ (fastProblem D P z).base = slack P z ∧
    (fastProblem D P z).δ (fastProblem D P z).base = (EPI.Mixed.numbers D).nominal P z := by
  have a : 1 ≤ P.a.toNat := by have := h.left; omega
  have b : (P.a.toNat:ℝ) = P.a := by rw [← Int.cast_natCast,Int.toNat_of_nonneg (by have := h.left; omega)]
  have c : (P.b.toNat:ℝ) = P.b := by rw [← Int.cast_natCast,Int.toNat_of_nonneg (by have := h.right; omega)]
  have e : (fastProblem D P z).base = P.ratio := by
    change (P.b.toNat:ℝ)/P.a.toNat = (P.b:ℝ)/P.a
    rw [b,c]
  rw [e]
  refine ⟨rfl,rfl,?_⟩
  change (pair D fast:ℝ) + (9-P.ratio+(P.ratio-z*P.ratio^2)) * ((P.a.toNat-1:ℕ):ℝ)/2 =
    (pair D fast:ℝ) + (9-z*P.ratio^2)*((P.a:ℝ)-1)/2
  rw [Nat.cast_sub a,b,Nat.cast_one]
  ring
end

section
/-! The uniform rotation bracket also holds eventually for arbitrary marked weights -/
theorem narrow_along {q : ℕ → Div} {m : ℕ → ℝ}
    (a : Along atTop q m EPI.Tail.r (fun _ => 1)) :
    ∀ᶠ i in atTop,
      let B := EPI.Mixed.select (q i) (m i)
      let u := EPI.Mixed.speed (q i) (m i)
      FastData (q i) B u → (fastProblem (q i) B u).Narrow := by
  have h := a.limits
  have s := h.ratio.sub (h.speed.mul (h.ratio.pow 2))
  rw [EPI.Tail.Z_eq] at s
  have v : 2.38 < U ∧ U < 2.403 ∧ 0.019 < U - EPI.Tail.R ∧ U - EPI.Tail.R < 0.060 := by
    unfold EPI.Tail.R U EPI.Tail.G
    obtain ⟨x,y⟩ := root_bounds
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  filter_upwards [h.ratio.eventually_const_lt v.1,h.ratio.eventually_lt_const v.2.1,
    s.eventually_const_lt v.2.2.1,s.eventually_lt_const v.2.2.2,
    h.nominal.eventually_const_lt (show (0.761:ℝ)<0.776 by norm_num),
    h.nominal.eventually_lt_const (show (0.776:ℝ)<0.8385 by norm_num)] with i b c d e f g
  intro B u t
  obtain ⟨a,k,y⟩ := nominal_problem t.contact (q i)
  obtain ⟨r,j,_⟩ := even_power t
  refine ⟨r,j,t.contact.lower,?_,?_,?_⟩
  · rw [a]
    exact ⟨b,c⟩
  · rw [k]
    exact ⟨d,e⟩
  · rw [y]
    exact ⟨f,g⟩
end

section
/-! The reduced speed is admissible for each mixed lower jet system -/
theorem mixed_admissible (y : FastData D P z) :
    admissible P.a.toNat P.b.toNat z.num.natAbs z.den := by
  obtain ⟨i,j,k⟩ := even_power y
  have h := y.contact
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
end

section
/-! Each length and the total jet cost agree with the original fast filtration -/
theorem mixed_length (y : FastData D P z) (c : (fastProblem D P z).Choice)
    (i : ℕ) (k : i < P.a.toNat) :
    c.f.q i = order z.den z.num.toNat P.a.toNat P.b.toNat (P.a.toNat-1-i) := by
  have t : c.f.T = 1/(EPI.Tail.Middle.speed z.num.toNat z.den:ℝ) := by
    rw [EPI.Tail.Middle.cast_speed,y.contact.numerator.2,Problem.Choice.f,c.near.family_T]
    rfl
  rw [Family.q,t,EPI.Tail.Middle.cast_speed,one_div_div,div_mul_eq_mul_div,
    show (z.den:ℝ)*(i+1) = ((z.den*(i+1):ℕ):ℝ) by push_cast; rfl,
    Int.floor_div_natCast,Int.floor_natCast,← Int.natCast_div,Int.toNat_sub]
  unfold order
  rw [show P.a.toNat - (P.a.toNat-1-i) = i+1 by omega]
  rfl

theorem mixed_length_sum (y : FastData D P z) (c : (fastProblem D P z).Choice) :
    ∑ i ∈ range P.a.toNat, (c.f.q i:ℤ) = floorSum P.b z := by
  have t := reduced_speed (show 0 < (z:ℝ) by linarith only [y.contact.lower])
  have u : c.f.T = 1/(EPI.Tail.Middle.speed z.num.natAbs z.den:ℝ) := by
    rw [t,Problem.Choice.f,c.near.family_T]
    rfl
  have h := Family.quota_sum (r:=c.f) (mixed_admissible y) u
  change _ = floorSum (P.b.toNat:ℤ) _ at h
  rw [t,Int.toNat_of_nonneg (by have := y.contact.right; omega)] at h
  exact h
end

section
/-! Recover the signed defect for arbitrary old multiplicities -/
theorem mixed_index (y : FastData D P z) (c : (fastProblem D P z).Choice) :
    c.f.index = -fastNeed D P z := by
  have h := c.interlace.1.index_double
  change 2*c.f.index = (P.a.toNat:ℤ)*(2*pair D fast+9*(P.a.toNat:ℤ)-11) -
    2*∑ i ∈ range P.a.toNat, (c.f.q i:ℤ) at h
  rw [mixed_length_sum y c,Int.toNat_of_nonneg (by have := y.contact.left; omega)] at h
  rw [fastNeed]
  linarith only [h,loss_fast D P.a (floorSum P.b z)]

theorem mixed_two_ranks [CharZero K] (y : FastData D P z) (c : (fastProblem D P z).Choice)
    {x : Fin 3 → K} (v : ∀ i, x i ≠ 0) :
    Function.Injective (c.f.jets x (pair D fast)) ∧
    Function.Surjective (c.f.jets x (pair D fast + 1)) ∧
    finrank K (LinearMap.ker (c.f.jets x (pair D fast + 1))) + (fastNeed D P z).toNat =
      P.a.toNat := by
  obtain ⟨a,b⟩ := c.tests v
  refine ⟨a,b,?_⟩
  have h := c.interlace.kernel v
  change (finrank K (LinearMap.ker (c.f.jets x (pair D fast + 1))):ℤ) =
    P.a.toNat + c.f.index at h
  rw [mixed_index y c] at h
  have := y.contact.left
  have := y.loss
  omega
end

section
/-! One rational perturbation controls both degrees throughout the nonuniform cone -/
theorem cone_two_ranks (K : Type u) [Field K] [CharZero K] :
    ConeEventually (fun D m =>
      let B := EPI.Mixed.select D m
      let u := EPI.Mixed.speed D m
      FastData D B u → ∀ η : ℝ, 0 < η →
      ∃ c : (fastProblem D B u).Choice, B.ratio < (c.t:ℝ) ∧ (c.t:ℝ) < B.ratio + η ∧
        (∀ i < B.a.toNat, c.f.q i = order u.den u.num.toNat B.a.toNat B.b.toNat (B.a.toNat-1-i)) ∧
        ∀ x : Fin 3 → K, (∀ i, x i ≠ 0) →
          Function.Injective (c.f.jets x (pair D fast)) ∧
          Function.Surjective (c.f.jets x (pair D fast + 1)) ∧
          finrank K (LinearMap.ker (c.f.jets x (pair D fast + 1))) + (fastNeed D B u).toNat =
            B.a.toNat) EPI.Tail.r (fun _ => 1) := by
  apply cone_of_sequences
  intro q m a
  filter_upwards [narrow_along a] with i h
  intro B u y η n
  obtain ⟨c,p,r⟩ := (h y).simultaneous n
  rw [(nominal_problem y.contact _).1] at p r
  exact ⟨c,p,r,mixed_length y c,fun _ v => mixed_two_ranks y c v⟩
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
