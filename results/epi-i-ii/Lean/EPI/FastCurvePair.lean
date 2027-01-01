import EPI.FastCurvePrime

/-! Part I, Proposition 2.1. The same marked surface has two prime plane equations with exactly the stated degrees and orders. Numerical genera here are arithmetic genera. -/
namespace EPI.Incidence.Coble.FastCurve
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}
variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {v' : Ten → L × L} {f' p' j' : R L} {a' : Div}
variable {b₀ : ℕ} {c₀ : K} {c' : L} {p₁ : L × L}
variable {S : Finset (Fin 9)} {δ : ℕ}
variable {i : Fin 9} {z : Pairs}
variable {W : Fin (m+1) → R K} {W' : Fin (m+1) → R L}
variable {b' : R L} {b₁ : R K}

variable {k : ℕ} {H₀ : H 3 K}
variable {Z : Fin (m+1) → R K} {α β : Seam.Rat K}
variable {Z' : Fin (m+1) → R L} {Q : Fin (m+1) → R K} {Q' : Fin (m+1) → R L}
variable {v₀ : Ten → Geometric K × Geometric K}
variable [CharZero K] [IsAlgClosed K]

def arithmeticGenus (a : Div) : ℤ := 1 + (norm a + Kdot a) / 2

theorem numbers :
    pair fast slow = 1 ∧
    (arithmeticGenus fast,norm fast,Kdot fast) = (2,-9,11) ∧
    (arithmeticGenus slow,norm slow,Kdot slow) = (1,-1,1) := by
  simp [arithmeticGenus,norm,Kdot,pair,canonical,slow,fast,systemClass,Fin.sum_univ_succ]

omit [CharZero K] [IsAlgClosed K] in
theorem distinct (b : Actual v fast f) (r : Actual v slow p)
    (l : Prime f) (t : Prime p) : ¬ f ∣ p ∧ ¬ p ∣ f := by
  have u : ((f.totalDegree):ℤ) = 67 := b.degree
  have w : ((p.totalDegree):ℤ) = 6 := r.degree
  constructor
  · rintro ⟨s,h⟩
    have z : s ≠ 0 := fun a => r.nz (by rw [h,a,mul_zero])
    rw [h,totalDegree_mul_of_isDomain b.nz z] at w
    omega
  rintro ⟨s,h⟩
  have z := (l.irreducible.isUnit_or_isUnit h).resolve_left t.not_isUnit
  rw [h,totalDegree_mul_of_isDomain r.nz z.ne_zero,unit_degree z] at u
  omega

structure PrimePair (π : Place T K L) (x : Point K) (v : Ten → L × L)
    (f s : R L) : Prop extends MarkedResult π x v f s where
  fast_actual : Actual v fast f
  fast_prime : Prime f
  separate : ¬ f ∣ s ∧ ¬ s ∣ f
  disk : ∀ τ, ∃ H k, Germ.Disk π x v f s τ H k

theorem solution_pair (e : FieldOfDefinition →+* K)
    (l : Equation (point e) F) (a : Aligned (point e) (direction u (affine F)))
    (d : Seed (point e) w r) (b : Center (point e) (affine F) u w g)
    (t : Solution (base (point e) (affine F) u w g) y) :
    ∃ s, PrimePair (standard K) (point e) (marks (genericMap K) y)
      (fastForm (genericMap K) y) s := by
  obtain ⟨s,h⟩ := Transverse.marked e l a d b (generic_inj K) t
  obtain ⟨x,z⟩ := prime e l a b t
  exact ⟨s,h,x,z,distinct x h.slow_actual z h.slow_prime,Germ.charts h⟩

theorem geometric_prime_pair (e : FieldOfDefinition →+* K) :
    ∃ v f s, PrimePair (standard K) (point e) v f s := by
  obtain ⟨F,z⟩ := sextic (opens e) (point_solves e)
  obtain ⟨_,_,_,_,_,a,d,b,t,_⟩ := simultaneous e z
  exact ⟨_,_,solution_pair e z a d b t⟩

theorem complex_prime_pair :
    ∃ v f s, PrimePair (standard ℂ) (Marked.marked ℂ) v f s :=
  geometric_prime_pair _

end
end EPI.Incidence.Coble.FastCurve
