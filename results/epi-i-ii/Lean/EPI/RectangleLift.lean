import EPI.BranchProduct
import EPI.SexticFull

/-! Rectangle equations over a ring and specialization to any field.
The prefactor B carries the powers of the two denominators, while
D is the derivative multiplier. The graph rows do not involve either. -/
namespace EPI.Roster.Rect
open EPI.Sextic.Sample Matrix Polynomial Module LinearMap
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩
variable {S : Type*} [CommRing S] {K : Type*} [Field K]
variable {H Q U L : ℕ}

def raw (a : S) (i j r l : ℕ) :=
  (j.choose r : S) * ((i+2*(j-r)).choose l : S) * (-a)^(i+2*(j-r)-l)

def binary (S : Type*) [CommRing S] (H i : ℕ) : S[X] := (1-X)^i * (1+X)^(H-i)

def factor (A B D : Contact → S) (e : Contact) (v k : ℕ) : S :=
  A e ^ v * D e ^ k * B e

def row (A B D : Contact → S) (H : ℕ) (g : Fin 5) (i j : ℕ) : Test → S
  | .opposite a s r l => raw (A (g,a,s)) i j r l
  | .matchAt a k => (binary S H i).coeff k *
      (factor A B D (g,a,false) (i+2*j) k - factor A B D (g,a,true) (i+2*j) k)

def main (A B D : Contact → S) (H Q U L : ℕ) :
    Matrix (Fin 5 × Row U L) (Col H Q) S :=
  .of fun a ij => row A B D H a.1 ij.1.val ij.2.val ((tests U L).get a.2)

def constants (A B D : Contact → S) (H Q : ℕ) :
    Matrix (Fin 5 × Fin 2) (Col H Q) S :=
  .of fun a ij => row A B D H a.1 ij.1.val ij.2.val (.matchAt a.2 0)

def full (A B D : Contact → S) (H Q U L : ℕ) :=
  (main A B D H Q U L).fromRows (constants A B D H Q)

theorem map_binary {T : Type*} [CommRing T] (f : S →+* T) (H i k : ℕ) :
    f ((binary S H i).coeff k) = (binary T H i).coeff k := by
  rw [← coeff_map]
  simp [binary]

theorem map_row {T : Type*} [CommRing T] (f : S →+* T) (A B D : Contact → S)
    (H g i j t) : f (row A B D H g i j t) = row (f ∘ A) (f ∘ B) (f ∘ D) H g i j t := by
  cases t <;> simp only [row,raw,factor,map_mul,map_sub,map_pow,map_natCast,map_neg,
    map_binary,Function.comp_apply]

def reciprocal (A : Contact → K) (U : ℕ) (e : Contact) : K := (den A e ^ U)⁻¹

def core (A : Contact → K) (H Q U L : ℕ) := main A (reciprocal A U) (scale A) H Q U L

def matrix (A : Contact → K) (H Q U L : ℕ) := full A (reciprocal A U) (scale A) H Q U L

def prefactorO (U : ℕ) (e : Contact) := invO (den point e) ^ U

theorem map_prefactorO (φ : O →+* K) (U : ℕ) :
    φ ∘ prefactorO U = reciprocal (φ ∘ point) U := by
  funext e
  rw [Function.comp_apply,prefactorO,map_pow,map_invO φ (den_nz e),map_den,
    reciprocal,inv_pow]

theorem row_lifts (φ : O →+* K) (U H g i j t) :
    φ (row point (prefactorO U) scaleO H g i j t) =
      row (φ ∘ point) (reciprocal (φ ∘ point) U) (scale (φ ∘ point)) H g i j t := by
  rw [map_row,map_prefactorO,show φ ∘ scaleO = _ from funext (map_scaleO φ)]

theorem map_core (φ : O →+* K) (H Q U L) :
    (main point (prefactorO U) scaleO H Q U L).map φ = core (φ ∘ point) H Q U L := by
  ext a ij
  exact row_lifts φ _ _ _ _ _ _

theorem map_matrix (φ : O →+* K) (H Q U L) :
    (full point (prefactorO U) scaleO H Q U L).map φ = matrix (φ ∘ point) H Q U L := by
  ext a ij
  cases a with
  | inl t => exact row_lifts φ U H t.1 ij.1.val ij.2.val ((tests U L).get t.2)
  | inr t => exact row_lifts φ U H t.1 ij.1.val ij.2.val (.matchAt t.2 0)

theorem reduced_factor (e v k U) :
    factor (reduce ∘ point) (reciprocal (reduce ∘ point) U) (scale (reduce ∘ point)) e v k =
      factorAt U (atBranch e.1 e.2.1 e.2.2) v k := by
  rw [factor,reduced_scale,reciprocal,den,reduced_product,Function.comp_apply,
    reduce_point,factorAt,div_eq_mul_inv]

theorem reduced_row (U H g i j t) :
    row (reduce ∘ point) (reciprocal (reduce ∘ point) U) (scale (reduce ∘ point)) H g i j t =
      entry H U (atBranch g) i j t := by
  cases t with
  | opposite a s r l =>
    rw [row,Function.comp_apply,reduce_point]
    rfl
  | matchAt a k =>
    rw [row,reduced_factor,reduced_factor]
    rfl

theorem reduced_core (H Q U L) :
    core (reduce ∘ point) H Q U L = complete H Q U L := by
  ext a ij
  exact reduced_row _ _ _ _ _ _

theorem reduced_matrix (H Q U L) :
    matrix (reduce ∘ point) H Q U L = allRows H Q U L := by
  ext a ij
  cases a with
  | inl t => exact reduced_row U H t.1 ij.1.val ij.2.val ((tests U L).get t.2)
  | inr t => exact reduced_row U H t.1 ij.1.val ij.2.val (.matchAt t.2 0)

theorem core_bound (φ : O →+* K) (inj : Function.Injective φ) (H Q U L) :
    (complete H Q U L).rank ≤ (core (φ ∘ point) H Q U L).rank := by
  rw [← reduced_core,← map_core,← map_core]
  exact specialized_rank _ _ _ inj

theorem full_bound (φ : O →+* K) (inj : Function.Injective φ) (H Q U L) :
    (allRows H Q U L).rank ≤ (matrix (φ ∘ point) H Q U L).rank := by
  rw [← reduced_matrix,← map_matrix,← map_matrix]
  exact specialized_rank _ _ _ inj

end
end EPI.Roster.Rect
