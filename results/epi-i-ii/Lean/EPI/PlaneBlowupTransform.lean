import EPI.PlaneBlowupCoords

/-! Divide the pullback by the prescribed exceptional multiplicity. The formula uses only coefficients and is natural under every change of rings. -/
namespace EPI.Incidence.Coble.PlaneBlowup
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}
open EPI.Leading
variable {z : Fin 2 → K} {Z : Fin 2 → L} {j : R K} {j' : R L} {h : L}
variable {i a : Fin 2} {m : ℕ} {P₀ : Bin A} {b : A}

def cut (i : Fin 2) (m : ℕ) (q : Bin A) : Bin A :=
  ∑ d ∈ q.support, C (q.coeff d) * X 0 ^ (d.degree-m) * X 1 ^ d i.rev

def strict (p : A × A) (i : Fin 2) (m : ℕ) (q : Bin A) :=
  cut i m (atPoint (markCoordinate p) q)

theorem cut_map (σ : A →+* B) (i : Fin 2) (m : ℕ) (q : Bin A) :
    MvPolynomial.map σ (cut i m q) = cut i m (MvPolynomial.map σ q) := by
  rw [cut,cut,map_sum]
  have e (d) : σ (q.coeff d) = (MvPolynomial.map σ q).coeff d := (coeff_map ..).symm
  simp only [map_mul,map_C,map_X,map_pow,e]
  symm
  apply sum_subset (support_map_subset σ q)
  intro j _ h
  rw [notMem_support_iff.mp h,map_zero,zero_mul,zero_mul]

theorem strict_map (σ : A →+* B) (p : A × A) (i : Fin 2) (m : ℕ) (q : Bin A) :
    MvPolynomial.map σ (strict p i m q) =
      strict (σ p.1,σ p.2) i m (MvPolynomial.map σ q) := by
  rw [strict,strict,cut_map,atPoint_map]
  have u : σ ∘ markCoordinate p = markCoordinate (σ p.1,σ p.2) := funext (coords_map σ p)
  rw [u]

theorem polar_monomial (i : Fin 2) (d : Fin 2 →₀ ℕ) (x : K) :
    polarMap i (monomial d x) = C x * X 0 ^ d.degree * X 1 ^ d i.rev := by
  have g := index_monomial x (d 0) (d 1)
  rw [index_eta] at g
  rw [g,map_mul,map_mul,polarMap_C,map_pow,map_pow,polarMap_X,polarMap_X,degree_eq,pow_add]
  fin_cases i <;> simp [ray,mul_pow] <;> ring

theorem divide (i : Fin 2) (b : ∀ d ∈ q.support, m ≤ d.degree) :
    polarMap i q = X 0 ^ m * cut i m q := by
  conv_lhs => rw [q.as_sum,map_sum]
  rw [cut,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d h
  rw [polar_monomial]
  have t : (X 0 : R K)^d.degree = X 0 ^ m * X 0 ^ (d.degree-m) :=
    by rw [← pow_add,Nat.add_sub_of_le (b d h)]
  rw [t]
  ring

theorem strict_factor (i : Fin 2) (b : q ∈ markedIdeal p ^ m) :
    blow p i q = X 0 ^ m * strict p i m q := by
  rw [strict,atPoint_eq]
  refine divide (q:=shift p q) (m:=m) i ?_
  intro d t
  exact le_of_not_gt (fun h => mem_support_iff.mp t (low b d h))

theorem strict_zero (p : K × K) (i : Fin 2) (q : R K) : strict p i 0 q = blow p i q := by
  have g := strict_factor i (m:=0) (q:=q) (p:=p) (by simp)
  rwa [pow_zero,one_mul,eq_comm] at g

end
end EPI.Incidence.Coble.PlaneBlowup
