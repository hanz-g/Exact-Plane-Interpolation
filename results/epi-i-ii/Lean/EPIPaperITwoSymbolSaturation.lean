import EPIPaperICrossingProfiles

/-! I, Lemma 3.1. A common saturation step suffices for any family of
trivializing charts, with the same global section on the two sides.
Only the two predecessor graded pieces enter the vanishing hypotheses. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
variable {A B : Type*} [CommRing A] [CommRing B]
variable {x y t g : A} {p q w u a b : ℕ}

structure Crossing (A B : Type*) [CommRing A] [CommRing B] where
  ρ : A →+* B
  x : A
  y : A
  t : A
  par : Parameter ρ t
  hx : ρ x ≠ 0
  hy : ρ y ≠ 0
  cop : IsRelPrime (ρ x) (ρ y)

def Crossing.rev (C : Crossing A B) : Crossing A B :=
  ⟨C.ρ,C.y,C.x,C.t,C.par,C.hy,C.hx,C.cop.symm⟩

def Crossing.weight (C : Crossing A B) (q w : ℕ) := initialWeightIdeal C.x C.t q w

def Crossing.profile (C : Crossing A B) (q p a b w : ℕ) :=
  allowed C.x C.y C.t q p a b w

theorem high (x t g : A) (q : ℕ) {N : ℕ} (l : w ≤ N) :
    t^N*g ∈ initialWeightIdeal x t q w := by
  apply Ideal.mul_mem_right
  simpa using monomial_mem_initialWeightIdeal x t q w 0 N (by simpa)

theorem ceil_mult (hq : 0 < q) (a : ℕ) : ceil (q*a) q = a := by
  exact le_antisymm ((ceil_le hq _ _).mpr le_rfl)
    (Nat.le_of_mul_le_mul_left (ceil_min hq _) hq)

variable [IsDomain A] [IsDomain B] [DecompositionMonoid B]

theorem Crossing.top (C : Crossing A B) (hq : 0 < q) (hp : 0 < p)
    (ha : 0 < a) (hb : 0 < b)
    (f : g ∈ C.weight q (q*a)) (s : g ∈ C.rev.weight p (p*b)) :
    g ∈ C.profile q p a b (q*a) ∧ g ∈ C.rev.profile p q b a (p*b) ∧
    ∃ r z : A, g = C.x^a*C.y^b*r + C.t*z ∧
      z ∈ C.profile q p a b (q*a-1) ∧ z ∈ C.rev.profile p q b a (p*b-1) := by
  obtain ⟨u,v⟩ := C.par.both_allowed C.hx C.hy C.cop hq hp
    le_rfl le_rfl (Nat.add_comm (q*a) (p*b)) f s
  obtain ⟨r,z,e⟩ := C.par.split_pair C.cop hq hp f s
  rw [ceil_mult hq,ceil_mult hp] at e
  refine ⟨u,v,r,z,e,?_⟩
  have l : C.x^a*C.y^b*r ∈ joint C.x C.y C.t q p (q*a) (p*b) := by
    apply Ideal.mul_mem_right
    simpa using mem_joint C.x C.y C.t q p (q*a) (p*b) a b 0 le_rfl le_rfl
  have d : C.t*z ∈ joint C.x C.y C.t q p (q*a) (p*b) := by
    have hg : g ∈ joint C.x C.y C.t q p (q*a) (p*b) := by
      rw [C.par.joint_eq C.hx C.hy C.cop hq hp]
      exact ⟨f,s⟩
    rw [e] at hg
    simpa using Ideal.sub_mem _ hg l
  have k := joint_le _ _ _ _ _ _ _ d
  exact C.par.predecessors C.hx C.hy C.cop hq hp ha hb k.1 k.2

section Global
variable {S ι : Type*} {R T : ι → Type*} [∀ i, CommRing (R i)] [∀ i, CommRing (T i)]
  [∀ i, IsDomain (R i)] [∀ i, IsDomain (T i)] [∀ i, DecompositionMonoid (T i)]

/-- The indicated one-sided predecessor symbol of every eligible
section is zero. The other side is absent from the premise. -/
def predecessorZero (C : ∀ i, Crossing (R i) (T i)) (ev : ∀ i, S → R i)
    (q p a b : ℕ) : Prop :=
  ∀ g, (∀ i, ev i g ∈ (C i).profile q p a b (q*a-1)) →
    ∀ i, ev i g ∈ (C i).weight q (q*a)

theorem saturate (C : ∀ i, Crossing (R i) (T i)) (ev : ∀ i, S → R i)
    (step : S → S) (mul : ∀ g i, ev i (step g) = (C i).t * ev i g)
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hb : 0 < b)
    (f : predecessorZero C ev q p a b)
    (s : predecessorZero (fun i => (C i).rev) ev p q b a) (g : S) (i : ι) :
    ev i g ∈ (C i).weight q (q*a) ∧ ev i g ∈ (C i).rev.weight p (p*b) := by
  let J (z : S) := ∀ j, ev j z ∈ (C j).weight q (q*a) ∧
      ev j z ∈ (C j).rev.weight p (p*b)
  have cancel (z : S) (h : J (step z)) : J z := by
    have both (j : ι) := by
      have d := h j
      rw [mul] at d
      exact (C j).par.predecessors (C j).hx (C j).hy (C j).cop hq hp ha hb d.1 d.2
    exact fun j => ⟨f z (fun l => (both l).1) j,s z (fun l => (both l).2) j⟩
  have down (N : ℕ) : J (step^[N] g) → J g := by
    induction N with
    | zero => exact id
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact fun h => ih (cancel _ h)
  apply down (max (q*a) (p*b)) _ i
  intro j
  have eq (n : ℕ) : ev j (step^[n] g) = (C j).t^n * ev j g := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',mul,ih,pow_succ',mul_assoc]
  rw [eq]
  exact ⟨high _ _ _ _ (le_max_left _ _), high _ _ _ _ (le_max_right _ _)⟩

end Global

end
end EPI.Incidence.Coble.TwoWeights
