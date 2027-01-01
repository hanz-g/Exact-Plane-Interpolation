import EPIPaperICommonChainFourFlags
import EPIPaperICommonChainCubicFlags

/-! One shear simultaneously realizes the two jet tests over the full open slope rectangle. -/

namespace EPI.FastChain
noncomputable section
set_option autoImplicit false
open Polynomial Finset
universe u
variable {R : Type u} [CommRing R] {x y u v t : R} {i j m n : ℕ}

section
/-! For every rational pair in the entire open box one shear realizes both tests. -/
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.TwoWeights.Applications
open EPI.Mixed EPI.Elliptic SmoothingWithArcs Cusp FastCurve
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide Module
variable {D : Coble.Div} {T : Powers} {z : ℚ} {σ : Equiv.Perm Ten}


def AllSlopes {p : Problem} {H : ℝ} (w : Wide.Window p H) (θ : ℝ) (m₀ : Ten → ℤ)
    (μ : ℤ) (F : Series) :=
  ∀ l s : ℚ, 0 < (l:ℝ)-p.lam → (l:ℝ)-p.lam < w.width θ →
    0 < p.σ p.base-s → p.σ p.base-s < w.width θ →
    Fits p m₀ μ F.P F.R l s ∧ Realized p m₀ μ F.P F.R l s ∧
    ∀ {K : Type u} [Field K] {f : K[X]} {a b c d : K},
      Switches f a b c d → Table.{u} f a b c d p.n F.P F.R

def ShearTest (D : Coble.Div) (T : Powers) (z : ℚ) (σ : Equiv.Perm Ten) :=
  ∃ (w : Wide.Window (slotProblem D T z σ) 0.84)
    (c : Placement w (fourth D σ)) (μ : ℤ), Lift μ ∧
      0 < w.width (fourth D σ) ∧
      AllSlopes.{u} w (fourth D σ) ((oldClass D).2 ∘ σ) μ (c.series μ) ∧
      (∀ i, i < T.a.toNat → (c.series μ).q i =
        order z.den z.num.toNat T.a.toNat T.b.toNat (T.a.toNat-1-i)) ∧
      ∀ (K : Type u) [Field K] [CharZero K] (x : Fin 3 → K), (∀ j, x j ≠ 0) →
        Function.Injective ((c.series μ).jets x (pair D fast)) ∧
        Function.Surjective ((c.series μ).jets x (pair D fast+1)) ∧
        (finrank K (LinearMap.ker ((c.series μ).jets x (pair D fast+1))):ℤ)
          = T.a-fastNeed D T z

theorem tested_shear (h : Tested.{u} D T z σ)
    (e : 8 ∣ Slots.long ((oldClass D).2 ∘ σ)-4*firstPair D σ) : ShearTest.{u} D T z σ := by
  obtain ⟨w,c,μ,hs,hw,hb,hq,_,hr⟩ := h
  have ht : (theta ((oldClass D).2 ∘ σ):ℝ) = fourth D σ := by
    unfold theta fourth
    push_cast
    rfl
  refine ⟨w,c,μ,hs,hw,?_,hq,hr⟩
  intro l s hl hu hv hw'
  have h₀ : Fits (slotProblem D T z σ) ((oldClass D).2 ∘ σ) μ
      (c.series μ).P (c.series μ).R l s := by
    unfold Fits
    rw [ht]
    exact hb l s hl hu hv hw'
  exact ⟨h₀,h₀.realized e,fun hf =>
    h₀.table (lt_of_lt_of_le (by decide) w.size) hf⟩

theorem prescribed_shear (h : Contact T z) (e : 2 ∣ T.a) (y : EPI.Mixed.Window D T z)
    {j k : Ten} (a : j ≠ 0) (b : k ≠ 0) (c : k ≠ j) :
    ∃ σ : Equiv.Perm Ten, σ 0 = 0 ∧ σ 8 = j ∧ σ 9 = k ∧ ShearTest.{u} D T z σ := by
  obtain ⟨σ,q,r,u,_,v,_,f⟩ := prescribed_ranks.{u} h e y a b c
  exact ⟨σ,q,r,u,tested_shear f v⟩

theorem one_shear (h : FastData D T z) : ShearTest.{u} D T z Slots.positions :=
  tested_shear (tested h.contact h.even h.window _) (placed_loops h.marks).2.1
end

section
/-! One lifted polynomial is sufficient on every common refinement and in both degrees. -/
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.TwoWeights.Applications
open EPI.Mixed EPI.Elliptic SmoothingWithArcs Cusp FastCurve
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide Module
variable {D : Coble.Div} {T : Powers} {z : ℚ} {σ : Equiv.Perm Ten}


variable {p : Problem} {H θ : ℝ} {w : Wide.Window p H}
  {m₀ : Ten → ℤ} {μ : ℤ} {F : Series}

theorem AllSlopes.lift {K : Type u} [Field K]
    (h : AllSlopes.{u} w θ m₀ μ F)
    (ρ : R →+* K) (hρ : Function.Surjective ρ) (A B C₀ D₀ : K)
    (ba : B ≠ A) (bc : B ≠ C₀) (bd : B ≠ D₀) (da : D₀ ≠ A) (dc : D₀ ≠ C₀) :
    ∃ q : R[X], q.natDegree ≤ 3 ∧ Switches (q.map ρ) A B C₀ D₀ ∧
      ∀ l s : ℚ, 0 < (l:ℝ)-p.lam → (l:ℝ)-p.lam < w.width θ →
        0 < p.σ p.base-s → p.σ p.base-s < w.width θ →
        Realized p m₀ μ F.P F.R l s ∧ Table.{u} (q.map ρ) A B C₀ D₀ p.n F.P F.R := by
  obtain ⟨q,hq,ht⟩ := lift_cubic ρ hρ A B C₀ D₀ ba bc bd da dc
  refine ⟨q,hq,ht,fun l s hl hl' hs hs' => ?_⟩
  obtain ⟨_,hm,hf⟩ := h l s hl hl' hs hs'
  exact ⟨hm,hf ht⟩

theorem AllSlopes.realize (h : AllSlopes.{u} w θ m₀ μ F) (hw : 0 < w.width θ) :
    ∃ l s : ℚ, 0 < l ∧ l < 1 ∧ 0 < s ∧ s < 1 ∧
      Fits p m₀ μ F.P F.R l s ∧ Realized p m₀ μ F.P F.R l s ∧
      ∀ {K : Type u} [Field K] {f : K[X]} {a b c d : K},
        Switches f a b c d → Table.{u} f a b c d p.n F.P F.R := by
  obtain ⟨l,al,bl⟩ := exists_rat_btwn (lt_add_of_pos_right p.lam hw)
  obtain ⟨s,as₀,bs⟩ := exists_rat_btwn (sub_lt_self (p.σ p.base) hw)
  have hv := h l s (sub_pos.mpr al) (by linarith only [bl])
    (sub_pos.mpr bs) (by linarith only [as₀])
  exact ⟨l,s,by exact_mod_cast hv.1.1,by exact_mod_cast hv.1.2.1,
    by exact_mod_cast hv.1.2.2.1,by exact_mod_cast hv.1.2.2.2.1,hv⟩
end

end
end EPI.FastChain
