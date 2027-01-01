import EPISharedHomogeneousNumerators
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BasicOpen
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! Fractions of a twisted section on polynomial projective space.
The same argument works for any set of variables. A single second variable
suffices to cancel the denominator on the chosen reference chart. -/
open AlgebraicGeometry CategoryTheory Opposite MvPolynomial
namespace EPI.Shared.Twist
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {σ : Type} {K : Type u} [Field K] {d : ℕ}

local notation "R" => MvPolynomial σ K
local notation "G" => homogeneousSubmodule σ K
local notation "P" => Proj G
local notation "T" => Proj.twistingSheaf G (d : ℤ)
local notation "D" i:arg => Proj.basicOpen G (X i : R)

private theorem lin (i : σ) : (X i : R) ∈ G 1 :=
  (mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X K i)

private theorem power (i : σ) (k : ℕ) : (X i : R)^k ∈ G k := by
  simpa only [Nat.nsmul_eq_mul, mul_one] using SetLike.pow_mem_graded k (lin (K := K) i)

private theorem sub (i : σ) (k : ℕ) : D i ≤ Proj.basicOpen G (X i ^ k) :=
  fun x hx h => hx (x.isPrime.mem_of_pow_mem k h)

def fraction (i : σ) (k : ℕ) (r : G (k+d)) (V : (P).Opens) (h : V ≤ D i) :
    Γ(T, V) :=
  Proj.twistingSheaf.const (Nat.cast_add k d) (r : R) (X i ^ k)
    r.property (power i k) V (h.trans (sub i k))

def restrict (i : σ) (s : Γ(T, (⊤ : (P).Opens))) : Γ(T, D i) :=
  (T).presheaf.map (homOfLE (le_top : D i ≤ ⊤)).op s

theorem exists_fraction (i : σ) (s : Γ(T, D i)) :
    ∃ (k : ℕ) (r : G (k+d)), s = fraction i k r (D i) le_rfl := by
  obtain ⟨k, j, hj, r, hr, he⟩ :=
    Proj.twistingSheaf.exists_eq_const_basicOpen (n := (d : ℤ))
      (lin (K := K) i) Nat.one_pos s
  have : j = k + d := by simpa only [Nat.mul_one, ← Nat.cast_add, Nat.cast_inj] using hj
  subst j
  exact ⟨k, ⟨r,hr⟩, he⟩

theorem cross (s : Γ(T, (⊤ : (P).Opens))) (i j : σ) (a b : ℕ)
    (r : G (a+d)) (t : G (b+d))
    (hi : restrict i s = fraction i a r (D i) le_rfl)
    (hj : restrict j s = fraction j b t (D j) le_rfl) :
    X j ^ b * (r : R) = X i ^ a * (t : R) := by
  let U := Proj.basicOpen G (X i * X j)
  have ui : U ≤ D i := (Proj.basicOpen_mul G _ _).le.trans inf_le_left
  have uj : U ≤ D j := (Proj.basicOpen_mul G _ _).le.trans inf_le_right
  have h : fraction i a r U ui = fraction j b t U uj := by
    have eq := congrArg ((T).presheaf.map (homOfLE ui).op) hi
    have eq' := congrArg ((T).presheaf.map (homOfLE uj).op) hj
    exact eq.symm.trans ((Proj.twistingSheaf.ext fun _ => rfl).trans eq')
  have hir := HomogeneousIdeal.mem_irrelevant_of_mem G (by decide : 0 < (1:ℕ) + 1)
    (SetLike.mul_mem_graded (lin (K := K) i) (lin (K := K) j))
  obtain ⟨N, hN⟩ := (Proj.twistingSheaf.const_eq_const_iff hir (Nat.cast_add a d)
    (Nat.cast_add b d) r.property (power i a) t.property (power j b)
    (ui.trans (sub i a)) (uj.trans (sub j b))).mp h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hN).resolve_left
    (pow_ne_zero N (mul_ne_zero (X_ne_zero i) (X_ne_zero j))))

theorem cancel {i j : σ} (hij : i ≠ j) {a b : ℕ} {r t : R}
    (h : X j ^ b * r = X i ^ a * t) : X i ^ a ∣ r := by
  have p : Prime (X i : R) := prime_X
  exact p.pow_dvd_of_dvd_mul_left a
    (fun e => hij (X_dvd_X.mp (p.dvd_of_dvd_pow e))) ⟨t,h⟩

theorem glue (s : Γ(T, (⊤ : (P).Opens))) (e : σ → ℕ) (r : ∀ i, G (e i+d))
    (hs : ∀ i, restrict i s = fraction i (e i) (r i) (D i) le_rfl)
    (F : G d) (hr : ∀ i, (r i : R) = X i ^ e i * (F : R)) :
    Proj.toTwistingSheaf G (rfl : (d : ℤ) = d) (⊤ : (P).Opens) F = s := by
  refine Proj.twistingSheaf.ext fun x => ?_
  have cover := Proj.iSup_basicOpen_eq_top G X (irrelevant_eq_span_X σ K).le
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (cover.ge x.property)
  let y : D i := ⟨x.val,hi⟩
  refine Eq.trans ?_ (congrArg (fun v : Γ(T, D i) => v.val y) (hs i)).symm
  let := x.val.isPrime
  let q : x.val.asHomogeneousIdeal.toIdeal.primeCompl :=
    ⟨(X i : R) ^ e i, fun h => hi (x.val.isPrime.mem_of_pow_mem _ h)⟩
  change Localization.mk (F : R) (1 : x.val.asHomogeneousIdeal.toIdeal.primeCompl) =
    Localization.mk (r i : R) q
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  simp [hr, q, mul_comm]

end
end EPI.Shared.Twist
