import EPIPaperICommonChainNormalizedColumns
import EPIPaperICommonChainEndpointSharp
import EPIPaperICommonChainScaledFrame
import Mathlib.Algebra.Polynomial.Reverse

/-! Pass from vertical orders through an arbitrary actual branch ring and shear frame. -/

namespace EPI.FastChain
noncomputable section
set_option autoImplicit false
open Finset Polynomial Module
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open EPI.Moment.Line (column clear Source)
universe u
variable {K : Type*} [Field K] {R : Type u} [CommRing R] [IsDomain R] {r : Series}
  {b : Fin 3 → K} {E : ℤ} {p : ℕ → K[X]} {n : ℕ}

section
/-! Polynomial divisibility descends from any branch ring with nonzero noninvertible parameter, including the reciprocal chart. -/
variable {φ : K[X] →+* R} {x : K} {f : K[X]}

omit [IsDomain R] in
theorem branch_root (hu : ¬ IsUnit (φ (X-C x))) (h : φ (X-C x) ∣ φ f) :
    X-C x ∣ f := by
  apply dvd_iff_isRoot.mpr
  by_contra e
  have v : IsUnit (φ (C (f.eval x))) := ((isUnit_iff_ne_zero.mpr e).map C).map φ
  have w := map_dvd φ (X_sub_C_dvd_sub_C_eval (a:=x) (p:=f))
  rw [map_sub φ f] at w
  exact hu (isUnit_of_dvd_unit ((dvd_sub_right h).mp w) v)

theorem branch_order (ht : φ (X-C x) ≠ 0) (hu : ¬ IsUnit (φ (X-C x))) :
    φ (X-C x)^n ∣ φ f ↔ (X-C x)^n ∣ f := by
  refine ⟨fun h => ?_,fun h => by simpa only [map_pow] using map_dvd φ h⟩
  induction n generalizing f with
  | zero => rw [pow_zero];exact one_dvd _
  | succ n ih =>
    rw [pow_succ'] at h ⊢
    obtain ⟨q,rfl⟩ := branch_root hu (dvd_of_mul_right_dvd h)
    rw [map_mul] at h
    exact mul_dvd_mul_left _ (ih ((mul_dvd_mul_iff_left ht).mp h))

theorem degree_from_fourth {N : ℕ} {B : ℤ} (hn : f.natDegree ≤ N) (he : f ≠ 0)
    (h : X^((N:ℤ)-B).toNat ∣ Polynomial.reflect N f) : (f.natDegree:ℤ) ≤ B := by
  by_contra! e
  have v := X_pow_dvd_iff.mp h (N-f.natDegree) (by omega)
  rw [coeff_reflect,revAt_le (Nat.sub_le _ _),Nat.sub_sub_self hn,coeff_natDegree] at v
  exact (leadingCoeff_ne_zero.mpr he) v
end

section
/-! A chart reads the cleared central coefficients in the actual symmetric power, up to any common unit. -/
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
variable {x : K} {U W : ℕ → ℤ} {H : ℤ}

structure Chart (x : K) (p : ℕ → K[X]) (n : ℕ) (R : Type u)
    [CommRing R] [IsDomain R] where
  base : K[X] →+* R
  regular : base (X-C x) ≠ 0
  closed : ¬ IsUnit (base (X-C x))
  bundle : ModuleCat.{u} R
  split : Basis Bool R bundle
  f : R
  top : Rˣ
  unit : Rˣ
  coeff : Fin (n+1) → R
  same : write (topScale (moved split f) top) n
      (fun i => (unit:R) * base (p i.val)) = write split n coeff

variable (g : Chart x p n R)
def Chart.t := g.base (X-C x)

def Chart.Converts (U W : ℕ → ℤ) : Prop :=
  ∀ H : ℤ, atLevel g.t H W g.coeff →
    ∀ i, i ≤ n → (X-C x)^((H-U i).toNat) ∣ p i

theorem Chart.convert
    (h : ∀ H, atLevel g.t H U (scaleCoeff g.top
        (fun i : Fin (n+1) => (g.unit:R) * g.base (p i.val))) ↔ atLevel g.t H W g.coeff) :
    g.Converts U W := by
  intro H ha i hi
  have a := (scale_bound _ _ _).mp ((h H).mpr ha) ⟨i,Nat.lt_succ_of_le hi⟩
  exact (branch_order g.regular g.closed).mp (g.unit.isUnit.dvd_mul_left.mp a)
end

section
/-! Local shears need only the three residue values, with independent rings and frames at the four ends. -/
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
variable {x : K} {U W : ℕ → ℤ} {H : ℤ}
variable (g : Chart x p n R) {s : ℚ}

theorem Chart.start (h : HasRamp n U s) (hs : 0 < s) (hs' : s < 1) (hf : g.t ∣ g.f) :
    g.Converts U U := by
  obtain ⟨z,hz⟩ := h
  have e := g.same
  rw [write_scale] at e
  exact g.convert fun _ => start_level hz hs hs' g.regular hf e

theorem Chart.second (h : HasRamp n U s) (hs : 0 < s) (hs' : s < 1)
    (hf : g.t ∣ 1-g.f) : g.Converts U (revLevel n U) := by
  obtain ⟨z,hz⟩ := h
  have e := g.same
  rw [write_scale] at e
  exact g.convert fun _ => second_level hz hs hs' g.regular hf e

theorem Chart.fourth (h : HasRamp n U (-s)) (hs : 0 < s) (hs' : s < 1)
    (hf : g.t ∣ 1+g.f) : g.Converts U (revLevel n U) := by
  obtain ⟨z,hz⟩ := h
  have e := g.same
  rw [write_scale] at e
  exact g.convert fun _ => fourth_level hz hs hs' g.regular hf e

def backwards (N : ℕ) (p : ℕ → K[X]) (i : ℕ) := Polynomial.reflect N (p i)

theorem Chart.fourthDegree {N : ℕ} (d : Chart 0 (backwards N p) n R)
    (h : d.Converts U W) (hn : ∀ i, i ≤ n → (p i).natDegree ≤ N)
    (a : atLevel d.t ((N:ℤ)-H) W d.coeff) :
    ∀ i, i ≤ n → p i ≠ 0 → ((p i).natDegree:ℤ) ≤ H + U i := by
  intro i hi he
  apply degree_from_fourth (hn i hi) he
  simpa only [map_zero,sub_zero,sub_add_eq_sub_sub,backwards] using h _ a i hi
end

section
/-! Endpoint orders from effective horizontal intersections before changing frames. -/
variable {S : Type u} [CommRing S] [IsDomain S]
  {x y : K} {q : ℕ → K[X]} {d : ℕ → ℕ → ℤ} {U W : ℕ → ℤ}
  {l : ℕ} {A B : ℤ}

/-- The two endpoints refer to a single monomial of the split bundle.
Zero coefficients require no vertical order. -/
def Along (g : Chart x p n R) (h : Chart y q n S) (l : ℕ)
    (d : ℕ → ℕ → ℤ) (A B : ℤ) : Prop :=
  ∀ i : Fin (n+1), (g.coeff i = 0 ∧ h.coeff i = 0) ∨
    ∃ c : ℕ → ℤ, Effective l (d i) c ∧ 0 ≤ c 0 ∧ 0 ≤ c (l+1) ∧
      g.t^(A+c 1).toNat ∣ g.coeff i ∧ h.t^(B+c l).toNat ∣ h.coeff i

theorem Along.bounds {g : Chart x p n R} {h : Chart y q n S}
    (e : Along g h l d A B)
    (w : ∀ i, i ≤ n → SharpPair l (d i) (U i) (W i)) :
    atLevel g.t A U g.coeff ∧ atLevel h.t B W h.coeff := by
  have t (i : Fin (n+1)) : g.t^(A-U i).toNat ∣ g.coeff i ∧
      h.t^(B-W i).toNat ∣ h.coeff i := by
    rcases e i with ⟨u,v⟩|⟨c,r,u,v,a,b⟩
    · rw [u,v]
      exact ⟨dvd_zero _,dvd_zero _⟩
    obtain ⟨e₁,e₂⟩ := (w i (by omega)).1 0 c r u v
    exact ⟨(pow_dvd_pow _ (show (A-U i).toNat ≤ (A+c 1).toNat by omega)).trans a,
      (pow_dvd_pow _ (show (B-W i).toNat ≤ (B+c l).toNat by omega)).trans b⟩
  exact ⟨fun i => (t i).1,fun i => (t i).2⟩
end

end
end EPI.FastChain
