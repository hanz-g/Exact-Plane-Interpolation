import EPIPaperICommonChainSlotModel
import EPIPaperICommonWideDual
import EPIPaperICommonApplicationPrescribedRanks

/-! The actual four pole arrays with prescribed short slots on one chain model for both ranks. -/

namespace EPI.FastChain
noncomputable section
set_option autoImplicit false
open Finset
variable {m n k r : ℕ} {a b t : ℤ} {c d e : ℕ → ℤ}

section
/-! The four weights in the two models coincide with the real parameters of the rank argument. -/
open EPI.Incidence.Coble EPI.Mixed EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
variable {p : Problem} {m₀ : Ten → ℤ} {μ : ℤ} {l s : ℚ}
  {P : Fin 3 → ℕ → ℤ} {R : ℕ → ℤ}

def Fits (p : Problem) (m₀ : Ten → ℤ) (μ : ℤ) (P : Fin 3 → ℕ → ℤ)
    (R : ℕ → ℤ) (l s : ℚ) :=
  Poles p (phase p (theta m₀) μ) P R l s

theorem Fits.big (h : Fits p m₀ μ P R l s) (A : LongModel k m₀ p.ν l)
    (i : ℕ) (hi : i ≤ p.n) (hp : 0 < p.a) :
    UnitTwist (inner 15 k) (A.degree p.n i) (P 0 i) (P 1 (p.n-i)) := by
  apply (A.columns _ _ hi).unit
  · have hh := (h.2.2.2.2 i (by unfold Problem.n at hi;omega)).1
    unfold Problem.κ Problem.c at hh
    convert hh using 1
    unfold pole
    push_cast
    ring
  have hh := (h.2.2.2.2 (p.n-i) (by unfold Problem.n;omega)).2.1
  unfold Problem.κ Problem.c at hh
  convert hh using 1
  unfold pole
  push_cast
  ring

theorem Fits.small (h : Fits p m₀ μ P R l s) (A : ShortModel k m₀ μ s)
    (i : ℕ) (hi : i ≤ p.n) (hp : 0 < p.a) :
    UnitTwist (inner 5 k) (A.degree p.n i) (P 2 i) (R (p.n-i)) := by
  apply (A.columns _ _ hi).unit
  · have hh := (h.2.2.2.2 i (by unfold Problem.n at hi;omega)).2.2.1
    unfold pole3 phase Problem.c at hh
    convert hh using 1
    unfold pole
    push_cast
    ring
  have hh := (h.2.2.2.2 (p.n-i) (by unfold Problem.n;omega)).2.2.2
  unfold pole4 phase Problem.c at hh
  convert hh using 1
  unfold pole
  push_cast
  ring
end

section
/-! Every rational point of the independent open rectangle has the same endpoint corrections. -/
open EPI.Incidence.Coble EPI.Mixed EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
variable {p : Problem} {m₀ : Ten → ℤ} {μ : ℤ} {l s : ℚ}
  {P : Fin 3 → ℕ → ℤ} {R : ℕ → ℤ}

def Realized (p : Problem) (m₀ : Ten → ℤ) (μ : ℤ) (P : Fin 3 → ℕ → ℤ)
    (R : ℕ → ℤ) (l s : ℚ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ (A : LongModel k m₀ p.ν l) (B : ShortModel k m₀ μ s),
    ∀ i, i < p.a →
      UnitTwist (inner 15 k) (A.degree p.n i) (P 0 i) (P 1 (p.n-i)) ∧
      UnitTwist (inner 5 k) (B.degree p.n i) (P 2 i) (R (p.n-i))

theorem Fits.realized (h : Fits p m₀ μ P R l s) (hm : 8 ∣ Slots.long m₀ - 4*p.ν) :
    Realized p m₀ μ P R l s := by
  obtain ⟨k,hk,⟨A⟩,⟨B⟩⟩ := characters m₀ hm μ l s
  refine ⟨k,hk,A,B,fun i hi => ?_⟩
  have hd : i ≤ p.n := by unfold Problem.n;omega
  exact ⟨h.big A i hd (by omega),h.small B i hd (by omega)⟩

theorem in_box {H θ : ℝ} {w : Wide.Window p H} {f : Series}
    (hb : FixedBox w θ μ f) (ht : (theta m₀:ℝ) = θ)
    (hm : 8 ∣ Slots.long m₀ - 4*p.ν) (hw : 0 < w.width θ) :
    ∃ l s : ℚ, 0 < l ∧ l < 1 ∧ 0 < s ∧ s < 1 ∧
      0 < (l:ℝ)-p.lam ∧ (l:ℝ)-p.lam < w.width θ ∧
      0 < p.σ p.base-s ∧ p.σ p.base-s < w.width θ ∧
      Realized p m₀ μ f.P f.R l s := by
  obtain ⟨l,hl,hl'⟩ := exists_rat_btwn (lt_add_of_pos_right p.lam hw)
  obtain ⟨s,hs,hs'⟩ := exists_rat_btwn (sub_lt_self (p.σ p.base) hw)
  have h₁ : (l:ℝ)-p.lam < w.width θ := by linarith only [hl']
  have h₂ : p.σ p.base-s < w.width θ := by linarith only [hs]
  have h : Fits p m₀ μ f.P f.R l s := by
    unfold Fits
    rw [ht]
    exact hb l s (by linarith only [hl]) h₁ (by linarith only [hs']) h₂
  exact ⟨l,s,by exact_mod_cast h.1,by exact_mod_cast h.2.1,by exact_mod_cast h.2.2.1,
    by exact_mod_cast h.2.2.2.1,sub_pos.mpr hl,h₁,sub_pos.mpr hs',h₂,h.realized hm⟩
end

section
/-! The same chain multidegrees, rational slopes and actual arrays work in both jet tests. -/
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.TwoWeights.Applications
open EPI.Mixed EPI.Elliptic SmoothingWithArcs Cusp FastCurve
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide Module
universe u
variable {D : Coble.Div} {T : Powers} {z : ℚ} {σ : Equiv.Perm Ten}

def ChainTest (D : Coble.Div) (T : Powers) (z : ℚ) (σ : Equiv.Perm Ten) :=
  ∃ (w : Wide.Window (slotProblem D T z σ) 0.84)
    (c : Placement w (fourth D σ)) (μ : ℤ) (l s : ℚ), Lift μ ∧
      0 < l ∧ l < 1 ∧ 0 < s ∧ s < 1 ∧
      Realized (slotProblem D T z σ) ((oldClass D).2 ∘ σ) μ
        (c.series μ).P (c.series μ).R l s ∧
      (∀ i, i < T.a.toNat → (c.series μ).q i =
        order z.den z.num.toNat T.a.toNat T.b.toNat (T.a.toNat-1-i)) ∧
      ∀ (K : Type u) [Field K] [CharZero K] (x : Fin 3 → K), (∀ j, x j ≠ 0) →
        Function.Injective ((c.series μ).jets x (pair D fast)) ∧
        Function.Surjective ((c.series μ).jets x (pair D fast+1)) ∧
        (finrank K (LinearMap.ker ((c.series μ).jets x (pair D fast+1))):ℤ)
          = T.a-fastNeed D T z

theorem tested_chains (h : Tested.{u} D T z σ)
    (e : 8 ∣ Slots.long ((oldClass D).2 ∘ σ)-4*firstPair D σ) : ChainTest.{u} D T z σ := by
  obtain ⟨w,c,μ,hs,hw,hb,hq,_,hr⟩ := h
  have ht : (theta ((oldClass D).2 ∘ σ):ℝ) = fourth D σ := by
    unfold theta fourth
    push_cast
    rfl
  obtain ⟨l,s,hl,hl',hu,hu',_,_,_,_,hg⟩ := in_box hb ht e hw
  exact ⟨w,c,μ,l,s,hs,hl,hl',hu,hu',hg,hq,hr⟩

theorem prescribed_chains (h : Contact T z) (e : 2 ∣ T.a) (y : EPI.Mixed.Window D T z)
    {j k : Ten} (a : j ≠ 0) (b : k ≠ 0) (c : k ≠ j) :
    ∃ σ : Equiv.Perm Ten, σ 0 = 0 ∧ σ 8 = j ∧ σ 9 = k ∧ ChainTest.{u} D T z σ := by
  obtain ⟨σ,q,r,u,_,v,_,f⟩ := prescribed_ranks.{u} h e y a b c
  exact ⟨σ,q,r,u,tested_chains f v⟩
end

end
end EPI.FastChain
