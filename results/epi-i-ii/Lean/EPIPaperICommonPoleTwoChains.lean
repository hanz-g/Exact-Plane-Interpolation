import EPIPaperICommonPoleSeriesRegularity
import EPIPaperICommonChainLocalBounds

/-! I, §7.1. Identify the signed exponents on the resolved long and short chains. The short integral shift cancels. -/

namespace EPI.FastChain.Pole
noncomputable section
set_option autoImplicit false
open Finset Polynomial
universe u
variable {K : Type u} [Field K] {r s : RatFunc K} {g : K[X]}

section
/-! I, §7.1. Recover the exponents directly on the two chains, with opposite column order. -/
variable {n L T : ℕ} {D B : ℕ → ℕ → ℤ}
    {P : Fin 3 → ℕ → ℤ} {R : ℕ → ℤ}

theorem compare_sharp {d : ℕ → ℤ} {a b c e : ℤ}
    (h : SharpPair L d a b) (k : SharpPair L d c e) : c ≤ a ∧ e ≤ b := by
  obtain ⟨f,hf,x,y,u,v⟩ := k.2 0
  have w := h.1 0 f hf x.ge y.ge
  omega

theorem sharp_orders {d : ℕ → ℤ} {a b : ℤ} (h : SharpPair L d a b) :
    left L d / ↑(L+1) = a ∧ right L d / ↑(L+1) = b := by
  have v := compare_sharp h (sharp_pair L d)
  have w := compare_sharp (sharp_pair L d) h
  rw [Nat.cast_succ]
  exact ⟨v.1.antisymm w.1,v.2.antisymm w.2⟩

/-- The opposite branch reads the complementary symmetric column. -/
def paired (n L T : ℕ) (D B : ℕ → ℕ → ℤ) : Branches where
  index j := if j = 2 then T+1 else L+1
  pos _ := by split <;> omega
  left j i := if j = 0 then left L (D i)
    else if j = 1 then right L (D (n-i)) else left T (B i)
  last i := right T (B (n-i))

def Matches (a : Branches) (k : ℕ) (P : Fin 3 → ℕ → ℤ) (R : ℕ → ℤ) : Prop :=
  (∀ j i, i < k → a.P j i = P j i) ∧ ∀ i, i < k → a.R i = R i

theorem paired_matches
    (h : ∀ i, i ≤ n → SharpPair L (D i) (P 0 i) (P 1 (n-i)))
    (k : ∀ i, i ≤ n → SharpPair T (B i) (P 2 i) (R (n-i))) :
    Matches (paired n L T D B) (n+1) P R := by
  constructor
  · intro j i hi
    fin_cases j
    · exact (sharp_orders (h i (by omega))).1
    · have e := (sharp_orders (h (n-i) (by omega))).2
      rw [Nat.sub_sub_self (by omega : i ≤ n)] at e
      exact e
    exact (sharp_orders (k i (by omega))).1
  intro i hi
  have e := (sharp_orders (k (n-i) (by omega))).2
  rw [Nat.sub_sub_self (by omega : i ≤ n)] at e
  exact e
end

section
/-! I, §7.1. Match both actual multidegrees, retaining the integral translation on the short chain. -/
open EPI.Moment.Rotation.Wide
variable {b : Fin 3 → K} {E : ℤ} {n L T : ℕ} {D B : ℕ → ℕ → ℤ}
    {P : Fin 3 → ℕ → ℤ} {R : ℕ → ℤ} {d m : ℕ} {t : EPI.Moment.Rotation.Model d m}

theorem Matches.orders {a : Branches} {y : ℕ → OpenLine b} (v : Matches a n P R)
    (h : Extends a E n y) : Orders n b E P R (fun i => rational b (y i)) := by
  constructor
  · intro i u
    rw [show (fun j => P j i) = (fun j => a.P j i) from funext fun j => (v.1 j i u).symm]
    exact h.orders.finiteAt i u
  intro i u
  rw [← v.2 i u]
  exact h.orders.infinity i u

def longShort (S : EqualRay.Subdivision t) : Branches :=
  paired t.r.n (inner 15 S.k) (inner 5 S.k) (S.big.degree t.r.n) (S.small.degree t.r.n)

theorem longShort_matches (S : EqualRay.Subdivision t) :
    Matches (longShort S) t.a (EqualRay.first t) (EqualRay.last t) := by
  have z : t.r.n + 1 = t.a := Nat.sub_add_cancel (EqualRay.positive t)
  have a := paired_matches (n:=t.r.n) (P:=EqualRay.first t) (R:=EqualRay.last t)
    (fun i v => (S.sharp i ((EqualRay.index_iff t i).mp v)).1)
    (fun i v => (S.sharp i ((EqualRay.index_iff t i).mp v)).2)
  rw [z] at a
  exact a

theorem varied_matches {r : Series} (a : Rounded r L T D B) (h : 0 < r.a) :
    Matches (paired r.n L T D B) r.a r.P r.R := by
  have k := paired_matches (P:=r.P) (R:=r.R) a.long a.short
  rw [show r.n+1=r.a from Nat.sub_add_cancel h] at k
  exact k
end

section
/-! I, §7.1. The integer shift of the short character cancels from every finite factor and from the fourth degree bound. -/
open EPI.Moment.Rotation.Wide
variable {b : Fin 3 → K} {E : ℤ} {n L T : ℕ} {D B : ℕ → ℕ → ℤ}
    {P : Fin 3 → ℕ → ℤ} {R : ℕ → ℤ} {d m : ℕ} {t : EPI.Moment.Rotation.Model d m}

theorem first_increasing (t : EPI.Moment.Rotation.Model d m)
    (j : Fin 3) (i k : ℕ) (h : i ≤ k) (w : k < t.a) :
    EqualRay.first t j i ≤ EqualRay.first t j k :=
  sub_le_sub (t.increasing j i k h w) le_rfl

theorem Orders.original {f : ℕ → RatFunc K}
    (h : Orders t.a b E (EqualRay.first t) (EqualRay.last t) f) (hb : Function.Injective b) :
    EqualRay.PoleBounds t b E (columns b (EqualRay.first t) t.a f) := by
  obtain ⟨v,w⟩ := h.bounds hb (first_increasing t)
  constructor
  · intro i hi j
    simpa only [EqualRay.first,sub_sub_sub_cancel_right] using v i hi j
  intro i hi hp
  rw [← EqualRay.translated_degree]
  exact w i hi hp
end

end
end EPI.FastChain.Pole
