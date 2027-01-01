import EPIPaperICommonChainPrescribedRanks

/-! Endpoint gluing, transport, uniqueness and existence for both arrays and all node scalars. -/

namespace EPI.FastChain
noncomputable section
set_option autoImplicit false
open Finset
variable {m n k r : ℕ} {a b t : ℤ} {c d e : ℕ → ℤ}

section
/-! Normalized coefficients are determined by the two end values, for arbitrary changes of node frame. -/
open Polynomial
variable {K : Type*} [Field K] {f g : ℕ → K[X]} {L R : ℕ → Kˣ}
  {v w : ℕ → K} {p : ℕ}

structure Section (n p : ℕ) (L R : ℕ → Kˣ) (v : ℕ → K) (f : ℕ → K[X]) : Prop where
  bound : ∀ i < n, (f i).natDegree ≤ if i=p then 1 else 0
  start : ∀ i < n, (f i).eval 0 = ↑(L i)*v i
  stop : ∀ i < n, (f i).eval 1 = ↑(R i)*v (i+1)

theorem Section.transport (h : Section n p L R v f) (i : ℕ) (hi : i<n) (he : i≠p) :
    ↑(L i)*v i = ↑(R i)*v (i+1) := by
  have hf := h.bound i hi
  rw [ite_eq_right he] at hf
  rw [← h.start i hi,← h.stop i hi,eq_C_of_natDegree_le_zero hf,eval_C,eval_C]

theorem propagate {Q : ℕ → Prop} (h₀ : Q 0) (he : Q n)
    (hs : ∀ i < n, i ≠ p → (Q i ↔ Q (i+1))) : ∀ i ≤ n, Q i := by
  have leftward : ∀ i ≤ p, i ≤ n → Q i := by
    intro i
    induction i with
    | zero => exact fun _ _ => h₀
    | succ i ih => exact fun ah bh =>
        (hs i (by omega) (by omega)).mp (ih (by omega) (by omega))
  have rightward : ∀ j : ℕ, p < n-j → Q (n-j) := by
    intro j
    induction j with
    | zero => exact fun _ => he
    | succ j ih =>
      intro hj
      refine (hs _ (by omega) (by omega)).mpr ?_
      rw [show n-(j+1)+1=n-j by omega]
      exact ih (by omega)
  intro i hi
  by_cases hp : i≤p
  · exact leftward i hp hi
  simpa only [Nat.sub_sub_self hi] using rightward (n-i) (by omega)

theorem Section.nodes (h : Section n p L R v f) (u : Section n p L R w g)
    (h₀ : v 0=w 0) (he : v n=w n) : ∀ i ≤ n, v i=w i := by
  refine propagate (p:=p) (Q:=fun i => v i=w i) h₀ he ?_
  intro i hi hn
  rw [← mul_right_inj' (L i).ne_zero,h.transport i hi hn,u.transport i hi hn,
    mul_right_inj' (R i).ne_zero]

theorem Section.unique (h : Section n p L R v f) (u : Section n p L R w g)
    (h₀ : v 0=w 0) (he : v n=w n) (i : ℕ) (hi : i<n) : f i=g i := by
  have e := h.nodes u h₀ he
  let t : Bool → K := fun b => if b then 1 else 0
  have hu : Function.Injective t := by intro a b; cases a <;> cases b <;> simp [t]
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ hu
  · intro a
    cases a
    · exact (h.start i hi).trans (by rw [e i hi.le,← u.start i hi]; rfl)
    exact (h.stop i hi).trans (by rw [e _ hi,← u.stop i hi]; rfl)
  rw [Fintype.card_bool]
  have a := h.bound i hi
  have b := u.bound i hi
  split at a <;> split at b <;> omega
end

section
/-! Interpolation on each component and transport of the degree-zero node values. -/
open Polynomial
variable {K : Type*} [Field K] {f g : ℕ → K[X]} {L R : ℕ → Kˣ}
  {v w : ℕ → K} {p : ℕ}

def segment (x y : K) := C x + C (y-x)*X

theorem extend_nodes (h : ∀ i < n, i ≠ p → ↑(L i)*v i = ↑(R i)*v (i+1)) :
    ∃ f : ℕ → K[X], Section n p L R v f := by
  refine ⟨fun i => segment (↑(L i)*v i) (↑(R i)*v (i+1)),?_,?_,?_⟩
  · intro i hi
    by_cases he : i=p
    · simp only [segment,he,ite_true]
      apply natDegree_add_le_of_degree_le
      · rw [natDegree_C]; decide
      exact (natDegree_mul_le).trans (by rw [natDegree_C,natDegree_X])
    rw [segment,h i hi he,sub_self,map_zero,zero_mul,add_zero,natDegree_C]
    exact Nat.zero_le _
  · intro i _
    simp [segment]
  intro i _
  simp [segment]

def carry (L R : ℕ → Kˣ) : ℕ → Kˣ
  | 0 => 1
  | i+1 => (R i)⁻¹*L i*carry L R i

theorem carry_step (L R : ℕ → Kˣ) (i : ℕ) (x : K) :
    ↑(L i)*(↑(carry L R i)*x) = ↑(R i)*(↑(carry L R (i+1))*x) := by
  rw [carry,Units.val_mul,Units.val_mul,← mul_assoc,← mul_assoc,← mul_assoc,
    ← mul_assoc,Units.mul_inv,one_mul]

theorem Section.forced (h : Section n p L R v f) (hp : n ≤ p) :
    v n = ↑(carry L R n)*v 0 := by
  suffices ∀ i ≤ n, v i = ↑(carry L R i)*v 0 from this n le_rfl
  intro i
  induction i with
  | zero => simp [carry]
  | succ i ih =>
    intro hi
    apply mul_left_cancel₀ (R i).ne_zero
    rw [← h.transport i hi (by omega),← carry_step,ih (by omega)]
end

section
/-! The unique possible matching equation disappears exactly in the nonintegral case. -/
open Polynomial
variable {K : Type*} [Field K] {f g : ℕ → K[X]} {L R : ℕ → Kˣ}
  {v w : ℕ → K} {p : ℕ}

theorem gluing (n p : ℕ) (L R : ℕ → Kˣ) (x y : K) :
    (∃ v f, Section n p L R v f ∧ v 0=x ∧ v n=y) ↔
      p<n ∨ y = ↑(carry L R n)*x := by
  constructor
  · rintro ⟨v,f,h,rfl,rfl⟩
    exact (lt_or_ge p n).imp_right h.forced
  intro h
  let v : ℕ → K := fun i => ↑(carry L R i)*(if i ≤ p then x else ↑(carry L R n)⁻¹*y)
  have hv : ∀ i < n, i ≠ p → ↑(L i)*v i = ↑(R i)*v (i+1) := by
    intro i _ he
    unfold v
    rw [carry_step]
    simp only [show i ≤ p ↔ i+1 ≤ p by omega]
  obtain ⟨f,hf⟩ := extend_nodes hv
  refine ⟨v,f,hf,by simp [v,carry],?_⟩
  unfold v
  split
  · exact (h.resolve_left (by omega)).symm
  rw [← mul_assoc,Units.mul_inv,one_mul]

theorem match_normalized (n : ℕ) (d : ℕ → ℤ) (L R : ℕ → Kˣ) (x y : K) :
    (∃ v f, Section n (slot n (left n d)) L R v f ∧ v 0=x ∧ v n=y) ↔
      left n d%((n:ℤ)+1) ≠ 0 ∨ y=↑(carry L R n)*x := by
  rw [gluing,Ne,← slot_eq]
  exact or_congr (lt_iff_le_and_ne.trans (and_iff_right (slot_le _ _))) Iff.rfl
end

section
/-! Chain corrections do not depend on the field or the gluing constants. -/
open EPI.Incidence.Coble EPI.Mixed EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
variable {p : Problem} {m₀ : Ten → ℤ} {μ : ℤ} {l s : ℚ}
  {P : Fin 3 → ℕ → ℤ} {R : ℕ → ℤ}

def FreeEnds (n : ℕ) (d : ℕ → ℤ) (a b : ℤ) : Prop :=
  ∃ (c : ℕ → ℤ) (p : ℕ), c 0=0 ∧ c (n+1)=0 ∧ c 1=a ∧ c n=b ∧
    (∀ i < n, change d c i = dot p i) ∧
    ∀ (K : Type*) [Field K] (L R : ℕ → Kˣ) (x y : K),
      ∃ v f, Section n p L R v f ∧ v 0=x ∧ v n=y

theorem UnitTwist.free (h : UnitTwist n d a b) : FreeEnds n d a b := by
  obtain ⟨c,q,hp,h₀,he,hl,hr,hc⟩ := h
  exact ⟨c,q,h₀,he,hl,hr,hc,fun _ _ _ _ _ _ => (gluing ..).mpr (.inl hp)⟩

theorem Realized.free (h : Realized p m₀ μ P R l s) :
    ∃ k : ℕ, 0 < k ∧ ∃ (A : LongModel k m₀ p.ν l) (B : ShortModel k m₀ μ s),
      ∀ i, i < p.a →
        FreeEnds (inner 15 k) (A.degree p.n i) (P 0 i) (P 1 (p.n-i)) ∧
        FreeEnds (inner 5 k) (B.degree p.n i) (P 2 i) (R (p.n-i)) := by
  obtain ⟨k,hk,A,B,f⟩ := h
  exact ⟨k,hk,A,B,fun i hi => ⟨(f i hi).1.free,(f i hi).2.free⟩⟩
end

end
end EPI.FastChain
