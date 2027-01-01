import EPIPaperICommonEqualRayFixedModel
import EPIPaperICommonChainActualJet

/-! I, §§6–7. Integral transfers preserve all Taylor matrices. One genuine pair of loops realizes the homogeneous rank data, without an angular window. -/

namespace EPI.FastChain.EqualRay
noncomputable section
set_option autoImplicit false
open Finset Polynomial Module
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open EPI.Moment.Line (column clear Source)
open EPI.Incidence.Coble EPI.Mixed
open EPI.Incidence.Coble.TwoWeights.Applications
open EPI.Incidence.Coble.AlgebraicGerm.EqualRay (system powers)
universe u
variable {K F : Type*} [Field K] [Field F] {d n : ℕ}
  {b : Fin 3 → K} {E : ℤ} {p : ℕ → K[X]}
  {t : EPI.Moment.Rotation.Model d n}
  {l s : ℚ}
open EPI.Elliptic EPI.Incidence.Coble.SmoothingWithArcs Cusp FastCurve

section
/-! Homogeneous scalar lines. Recover both actual characters for the original marking from the finite or uniform unshifted witness, including the integral translation of the short loop. -/
def twist (d n : ℕ) := (n:ℤ) - 2 * Kdot (system d n)
def marks (d n : ℕ) := (oldClass (system d n)).2 ∘ Slots.positions

theorem scalar_marks (d n : ℕ) : marks d n = fun _ => twist d n := by
  ext i
  simp [marks,system,oldClass,canonical,twist,sub_eq_add_neg]

theorem phases (t : EPI.Moment.Rotation.Model d n) :
    8 ∣ Slots.long (marks d n) - 4*t.r.ν ∧ theta (marks d n) = twist d n := by
  rw [scalar_marks]
  constructor
  · change 8 ∣ Slots.long (fun _ => twist d n) - 4*((n:ℤ)%2)
    dsimp only [Slots.long,twist]
    omega
  unfold theta Slots.short
  push_cast
  ring

def first (t : EPI.Moment.Rotation.Model d n) (j : Fin 3) (i : ℕ) :=
  t.P j i - if j = 2 then twist d n else 0

def last (t : EPI.Moment.Rotation.Model d n) (i : ℕ) := t.R i + twist d n

theorem translate (h : t.r.Characters t.μ t.P t.R l s) :
    Fits t.r (marks d n) t.μ (first t) (last t) l s := by
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun i hi => ?_⟩
  obtain ⟨a,b,c,e⟩ := h.2.2.2.2 i hi
  refine ⟨by simpa [first] using a,by simpa [first] using b,?_,?_⟩
  · rw [(phases t).2]
    simp only [pole3,phase,first,ite_true,eq_self,Strict] at c ⊢
    push_cast
    constructor <;> linarith only [c.1,c.2]
  rw [(phases t).2]
  unfold pole4 phase last Strict
  push_cast
  constructor <;> linarith only [e.1,e.2]
end

section
/-! A whole integral shift between marked poles induces a linear equivalence of the actual polynomial coefficient spaces. All Taylor maps commute, in every degree. -/
variable {I : Type*} [Fintype I]

def move (P : I → ℕ → ℤ) (c : I → ℤ) (j : I) (i : ℕ) := P j i - c j

def compensate (R : ℕ → ℤ) (c : I → ℤ) (i : ℕ) := R i + ∑ j, c j

theorem clear_move (P : I → ℕ → ℤ) (c : I → ℤ) (b : I → K) (a : ℕ) :
    clear a (move P c) b = clear a P b := by
  ext1 i
  simp only [Line.clear,move,sub_sub_sub_cancel_right]

theorem total_move (P : I → ℕ → ℤ) (c : I → ℤ) (i : ℕ) :
    Line.total (move P c) i = Line.total P i - ∑ j, c j :=
  sum_sub_distrib (fun j => P j i) c

variable (P : I → ℕ → ℤ) (R : ℕ → ℤ) (c : I → ℤ) (a : ℕ) (E : ℤ)

theorem column_size (i : ℕ) :
    E+1+Line.total (move P c) i+compensate R c i = E+1+Line.total P i+R i := by
  rw [total_move,compensate]
  abel

def regrade (K : Type*) [Field K] :
    Source K a E (Line.total (move P c)) (compensate R c) ≃ₗ[K]
    Source K a E (Line.total P) R :=
  LinearEquiv.piCongrRight fun i =>
    LinearEquiv.ofEq _ _ (congrArg (fun x : ℤ => degreeLT K x.toNat)
      (column_size P R c E i.val))

theorem regrade_jets (b : I → K) (q : ℕ → ℕ)
    (x : Source K a E (Line.total (move P c)) (compensate R c)) :
    Line.taylorJets a E (Line.total (move P c)) (compensate R c) (clear a (move P c) b) q x =
      Line.taylorJets a E (Line.total P) R (clear a P b) q (regrade P R c a E K x) := by
  funext i j
  rw [Line.taylorJets,Line.oriented_apply,Line.taylorJets,Line.oriented_apply,clear_move]
  unfold functional
  refine sum_congr rfl fun k hk => ?_
  dsimp only
  rw [Line.column_eq _ (mem_range.mp hk),Line.column_eq _ (mem_range.mp hk)]
  rfl
end

section
/-! Both matrix ranks and the upper kernel size use the literal shifted pole bounds from the homogeneous chain, also outside the open window. -/
def transfer (d n : ℕ) (j : Fin 3) := if j = 2 then twist d n else 0

theorem last_eq (t : EPI.Moment.Rotation.Model d n) :
    last t = compensate t.R (transfer d n) := by
  funext i
  simp [last,compensate,transfer]

def readout (t : EPI.Moment.Rotation.Model d n) (b : Fin 3 → K) (E : ℤ) :=
  Line.taylorJets t.a E (Line.total (first t)) (last t) (Line.clear t.a (first t) b) t.q

theorem transport (t : EPI.Moment.Rotation.Model d n) (b : Fin 3 → K) (E : ℤ) :
    ∃ e : Source K t.a E (Line.total (first t)) (last t) ≃ₗ[K]
        Source K t.a E (Line.total t.P) t.R,
      readout t b E = (t.jets b E).comp e.toLinearMap := by
  unfold readout
  rw [last_eq]
  refine ⟨regrade t.P t.R (transfer d n) t.a E K,?_⟩
  exact LinearMap.ext fun x => regrade_jets t.P t.R (transfer d n) t.a E b t.q x

theorem ranks [CharZero K] (t : EPI.Moment.Rotation.Model d n) (hb : ∀ i, b i ≠ 0) :
    Function.Injective (readout t b (EPI.Tail.e d n)) ∧
    Function.Surjective (readout t b (EPI.Tail.e d n+1)) ∧
    (finrank K (LinearMap.ker (readout t b (EPI.Tail.e d n+1))):ℤ) = t.a-t.δ := by
  obtain ⟨e,x⟩ := transport t b (EPI.Tail.e d n)
  obtain ⟨f,y⟩ := transport t b (EPI.Tail.e d n+1)
  obtain ⟨a,b',c⟩ := t.rank hb
  rw [x,y]
  refine ⟨a.comp e.injective,b'.comp f.surjective,?_⟩
  rw [LinearMap.ker_comp]
  have g := (f.submoduleMap (Submodule.comap f.toLinearMap
    (LinearMap.ker (t.jets b (EPI.Tail.e d n+1))))).finrank_eq
  rw [Submodule.map_comap_eq_of_surjective f.surjective] at g
  rwa [g]
end

section
/-! The old 16- and 6-edge loops realize the translated thresholds on one common integral subdivision, without a window or a bound on the order. -/
theorem positive (t : EPI.Moment.Rotation.Model d n) : 0 < t.a := by
  have := t.parameters.fastPow
  omega

structure Subdivision (t : EPI.Moment.Rotation.Model d n) where
  l : ℚ
  s : ℚ
  k : ℕ
  hk : 0 < k
  fit : Fits t.r (marks d n) t.μ (first t) (last t) l s
  big : LongModel k (marks d n) t.r.ν l
  small : ShortModel k (marks d n) t.μ s
  sharp : ∀ i, i < t.a →
    SharpPair (inner 15 k) (big.degree t.r.n i) (first t 0 i) (first t 1 (t.r.n-i)) ∧
    SharpPair (inner 5 k) (small.degree t.r.n i) (first t 2 i) (last t (t.r.n-i))

theorem subdivision (t : EPI.Moment.Rotation.Model d n) : Nonempty (Subdivision t) := by
  obtain ⟨l,s,h⟩ := t.character
  have v := translate h
  obtain ⟨k,hk,B,S,g⟩ := (v.realized (phases t).1).sharp
  exact ⟨l,s,k,hk,v,B,S,g⟩

theorem Subdivision.ramps (S : Subdivision t) :
    HasRamp t.r.n (first t 0) S.l ∧ HasRamp t.r.n (first t 1) S.l ∧
    HasRamp t.r.n (first t 2) (1-S.s) ∧ HasRamp t.r.n (last t) (-S.s) :=
  S.fit.ramps (positive t)
end

section
/-! I, §§6–7. Four branch inequalities for an actual homogeneous model with its own rational slopes. The two integral shifts cancel at the fourth branch. -/
def Branches (S : Subdivision t) (b : Fin 3 → K) (E : ℤ) (p : ℕ → K[X]) : Prop :=
  ∃ (R₀ : Type u) (_ : CommRing R₀) (_ : IsDomain R₀)
    (R₁ : Type u) (_ : CommRing R₁) (_ : IsDomain R₁)
    (R₂ : Type u) (_ : CommRing R₂) (_ : IsDomain R₂)
    (R₃ : Type u) (_ : CommRing R₃) (_ : IsDomain R₃)
    (N : ℕ) (a : Chart (b 0) p t.r.n R₀) (c : Chart (b 1) p t.r.n R₁)
    (g : Chart (b 2) p t.r.n R₂) (h : Chart 0 (backwards N p) t.r.n R₃),
    (∀ i, i ≤ t.r.n → (p i).natDegree ≤ N) ∧
    a.t ∣ a.f ∧ c.t ∣ 1-c.f ∧ g.t ∣ g.f ∧ h.t ∣ 1+h.f ∧
    Along a c (inner 15 S.k) (S.big.degree t.r.n) (first t 0 t.r.n) (first t 1 t.r.n) ∧
    Along g h (inner 5 S.k) (S.small.degree t.r.n)
      (first t 2 t.r.n) ((N:ℤ)-(E+Line.total (first t) t.r.n))

theorem index_iff (t : EPI.Moment.Rotation.Model d n) (i : ℕ) :
    i ≤ t.r.n ↔ i < t.a := by
  change i ≤ t.a-1 ↔ _
  have := positive t
  omega

theorem Branches.poles {S : Subdivision t} (a : Branches.{u} S b E p) :
    (∀ i, i < t.a → ∀ j, (X-C (b j))^(t.P j (t.a-1)-t.P j i).toNat ∣ p i) ∧
    ∀ i, i < t.a → p i ≠ 0 → ((p i).natDegree:ℤ) ≤ E + Line.total t.P (t.a-1) + t.R i := by
  obtain ⟨R₀,_,_,R₁,_,_,R₂,_,_,R₃,_,_,N,g₀,g₁,g₂,g₃,hN,u₀,u₁,u₂,u₃,ht,hz⟩ := a
  obtain ⟨p₀,p₁⟩ := ht.bounds (U:=first t 0) (W:=revLevel t.r.n (first t 1))
    (fun i h => (S.sharp i ((index_iff t i).mp h)).1)
  obtain ⟨p₂,p₃⟩ := hz.bounds (U:=first t 2) (W:=revLevel t.r.n (last t))
    (fun i h => (S.sharp i ((index_iff t i).mp h)).2)
  obtain ⟨v₀,v₁,v₂,v₃⟩ := S.ramps
  obtain ⟨hl,hl',hs,hs',_⟩ := S.fit
  norm_cast at hl hl' hs hs'
  constructor
  · intro i hi j
    have u := (index_iff t i).mpr hi
    have w : first t j t.r.n - first t j i = t.P j (t.a-1)-t.P j i :=
      sub_sub_sub_cancel_right ..
    rw [← w]
    fin_cases j
    · exact g₀.start v₀ hl hl' u₀ _ p₀ i u
    · exact g₁.second v₁ hl hl' u₁ _ p₁ i u
    · exact g₂.start v₂ (sub_pos.mpr hs') (by linarith only [hs]) u₂ _ p₂ i u
  intro i hi e
  have h := g₃.fourthDegree (g₃.fourth v₃ hs hs' u₃) hN p₃ i ((index_iff t i).mpr hi) e
  rw [last_eq] at h
  change _ ≤ E + Line.total (move t.P (transfer d n)) (t.a-1) + compensate t.R (transfer d n) i at h
  rw [total_move,compensate] at h
  exact h.trans (by omega)
end

end
end EPI.FastChain.EqualRay
