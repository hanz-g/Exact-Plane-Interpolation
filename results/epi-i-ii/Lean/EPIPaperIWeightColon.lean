import EPIPaperIActualInitialWeightIdeals
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Coprime.Lemmas

/-! I, Lemma 3.1. Remove one power of the base parameter in the
actual weighted ideals. Only the residue domain, the kernel of
specialization and the two nonzero elements are used. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
variable {A B : Type*} [CommRing A] [CommRing B]
variable {x y t g : A} {p q w u a b : ℕ}

def ceil (w q : ℕ) := (w+q-1)/q

theorem ceil_le (hq : 0 < q) (w i : ℕ) : ceil w q ≤ i ↔ w ≤ q*i := by
  rw [ceil,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hq,Nat.succ_mul,Nat.mul_comm i q]
  omega

theorem ceil_min (hq : 0 < q) (w : ℕ) : w ≤ q * ceil w q :=
  (ceil_le hq w _).mp le_rfl

theorem mem_pow (x t : A) (q w : ℕ) (i : ℕ) (h : w ≤ q*i) :
    x^i ∈ initialWeightIdeal x t q w := by
  simpa using monomial_mem_initialWeightIdeal x t q w i 0 (by omega)

theorem monotone_weight (x t : A) (q : ℕ) (a : u ≤ w) :
    initialWeightIdeal x t q w ≤ initialWeightIdeal x t q u := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,k,h,rfl⟩
  exact monomial_mem_initialWeightIdeal x t q u i k (a.trans h)

theorem split_weight (hq : 0 < q) (h : g ∈ initialWeightIdeal x t q w) :
    ∃ r s : A, g = x^ceil w q * r + t*s ∧ s ∈ initialWeightIdeal x t q (w-1) := by
  unfold initialWeightIdeal at h
  induction h using Submodule.span_induction with
  | mem z r =>
    obtain ⟨i,k,h,rfl⟩ := r
    cases k with
    | zero =>
      obtain ⟨r,hr⟩ := pow_dvd_pow x ((ceil_le hq w i).mpr (by omega))
      exact ⟨r,0,by rw [pow_zero,mul_one,hr,mul_zero,add_zero],Ideal.zero_mem _⟩
    | succ k =>
      exact ⟨0,x^i*t^k,by rw [pow_succ];ring,
        monomial_mem_initialWeightIdeal x t q _ i k (by omega)⟩
  | zero => exact ⟨0,0,by simp,Ideal.zero_mem _⟩
  | add z z' _ _ hz hz' =>
    obtain ⟨r,s,rfl,l⟩ := hz
    obtain ⟨r',s',rfl,l'⟩ := hz'
    exact ⟨r+r',s+s',by ring,Ideal.add_mem _ l l'⟩
  | smul c z _ hz =>
    obtain ⟨r,s,rfl,l⟩ := hz
    exact ⟨c*r,c*s,by rw [smul_eq_mul];ring,Ideal.mul_mem_left _ c l⟩

structure Parameter (ρ : A →+* B) (t : A) : Prop where
  ne : t ≠ 0
  vanish : ρ t = 0
  ker : ∀ z, ρ z = 0 → t ∣ z
  onto : Function.Surjective ρ

variable {ρ : A →+* B}

theorem Parameter.special_dvd (P : Parameter ρ t) (hq : 0 < q)
    (h : g ∈ initialWeightIdeal x t q w) : ρ x ^ ceil w q ∣ ρ g := by
  obtain ⟨r,s,rfl,_⟩ := split_weight hq h
  exact ⟨ρ r,by rw [map_add,map_mul,map_pow,map_mul,P.vanish,zero_mul,add_zero]⟩

theorem Parameter.colon [IsDomain A] [IsDomain B] (P : Parameter ρ t)
    (hx : ρ x ≠ 0) (hq : 0 < q) (h : t*g ∈ initialWeightIdeal x t q w) :
    g ∈ initialWeightIdeal x t q (w-1) := by
  obtain ⟨r,s,e,m⟩ := split_weight hq h
  have l := congrArg ρ e
  rw [map_mul,P.vanish,zero_mul,map_add,map_mul,map_pow,map_mul,P.vanish,zero_mul,add_zero] at l
  obtain ⟨r',rfl⟩ := P.ker r ((mul_eq_zero.mp l.symm).resolve_left (pow_ne_zero _ hx))
  have eq : g = r' * x^ceil w q + s := mul_left_cancel₀ P.ne (e.trans (by ring))
  rw [eq]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _
    (mem_pow x t q _ _ ((Nat.sub_le w 1).trans (ceil_min hq w)))) m

end
end EPI.Incidence.Coble.TwoWeights
