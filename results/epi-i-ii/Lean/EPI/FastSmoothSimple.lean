import EPI.FastSmoothFactor

/-! A product of pairwise disjoint linear factors has only simple finite roots. This test still applies when one factor is the line at infinity. -/
namespace EPI.Incidence.Coble.FastSmooth
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}
open EPI.Leading
variable {z : Fin 2 → K} {Z : Fin 2 → L} {j : R K} {j' : R L} {h : L}
variable {m : ℕ} {D : Fin (m+1) → H n K} {E : Fin (m+1) → H n L}
variable {t : K} {k : Fin n}
variable {x₀ : Point K} {r₀ w₁ : Levels → R K} {y₀ : Fin 2 → K}
variable {A₀ B₀ C₀ D₀ k₀ k₁ : K} {q₀ Q₀ : Bin K}

theorem simple_product [Fintype ι] (B : ι → Bin K)
    (q : ∀ i, SimpleFinite (B i))
    (r : ∀ i j t, atPair t 1 (B i) = 0 → atPair t 1 (B j) = 0 → i = j) :
    SimpleFinite (∏ i, B i) := by
  classical
  intro t h
  rw [map_prod] at h
  obtain ⟨i,_,v⟩ := Finset.prod_eq_zero_iff.mp h
  rw [← mul_prod_erase _ _ (mem_univ i),pderiv_mul,map_add,map_mul,map_mul,v,zero_mul,
    add_zero,map_prod]
  exact mul_ne_zero (q i t v) (prod_ne_zero_iff.mpr fun j l a =>
    (mem_erase.mp l).1 (r j i t a v))

theorem SimpleFinite.scale (l : SimpleFinite q₀) (p : a ≠ 0) :
    SimpleFinite (C a * q₀) := by
  intro t h
  rw [map_mul,pair_const] at h
  rw [pderiv_mul,pderiv_C,zero_mul,zero_add,map_mul,pair_const]
  exact mul_ne_zero p (l t ((mul_eq_zero.mp h).resolve_left p))

theorem SimpleFinite.cancel (l : SimpleFinite (C a * q₀)) : SimpleFinite q₀ := by
  intro t h
  have k := l t (by rw [map_mul,h,mul_zero])
  rw [pderiv_mul,pderiv_C,zero_mul,zero_add,map_mul] at k
  exact right_ne_zero_of_mul k

def strands (x : Point K) (a b c d : K) :=
  C (x 4) * ∏ i, strand a b c d (parameters x i)

theorem strands_simple (e : FieldOfDefinition →+* K) (h : A₀ * D₀ - B₀ * C₀ ≠ 0) :
    SimpleFinite (strands (point e) A₀ B₀ C₀ D₀) :=
  (simple_product _ (fun _ => strand_simple h)
    fun _ _ _ p q => parameter_inj (point_solves e) (opens e) (strand_unique h p q)).scale
      (opens e).top

theorem strands_eval (x : Point K) (u v w y a b : K) :
    atPair a b (strands x u v w y) = atPair (u*a+v*b) (w*a+y*b) (splitForm x) := by
  simp only [strands,splitForm,map_mul,map_prod,strand_value,pair_const,map_sub,pair_left,pair_right]

theorem simple_test [CharZero K] (e : FieldOfDefinition →+* K)
    (h : A₀ * D₀ - B₀ * C₀ ≠ 0) (l : k₁ ≠ 0)
    (r : ∀ a b, k₀ * atPair a b q₀ =
      k₁ * atPair (A₀*a+B₀*b) (C₀*a+D₀*b) (splitForm (point e))) :
    SimpleFinite q₀ := by
  have p : C k₀ * q₀ = C k₁ * strands (point e) A₀ B₀ C₀ D₀ :=
    pair_ext fun a b => by rw [map_mul,map_mul,pair_const,pair_const,strands_eval,r]
  apply SimpleFinite.cancel (a:=k₀)
  rw [p]
  exact (strands_simple e h).scale l

theorem split_right (e : FieldOfDefinition →+* K) (n : t ≠ 0) :
    atPair 0 t (splitForm (point e)) ≠ 0 := by
  rw [splitForm,map_mul,map_prod,pair_const]
  refine mul_ne_zero (opens e).top (prod_ne_zero_iff.mpr fun _ _ => ?_)
  rwa [map_sub,map_mul,pair_right,pair_left,mul_zero,sub_zero]

end
end EPI.Incidence.Coble.FastSmooth
