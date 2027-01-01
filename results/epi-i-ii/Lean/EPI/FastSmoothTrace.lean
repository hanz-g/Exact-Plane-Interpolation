import EPI.FastSmoothLeading

/-! Leading term of a plane equation pulled back along a chosen branch. This works at any affine center and for any extracted common factor. -/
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
variable {w₂ g₂ : Levels → R L} {g₁ : Levels → R K}
variable {old moved : Ten → L × L} {S : Fin 3 → L}
variable {i₀ : Fin 2} {p₁ : K × K} {w₀ v₀ : Fin 2 → K}
variable {t₁ : Deformation π}
variable {k₁₀ : Ten}
variable {j₀ : Levels}
variable {s₀ : Data K} {s₁ : Data L} {i : Fin 2}
variable {H₀ : Bin K} {Y₀ : Fin 2 → Bin K}

def reduced (x : Point K) (H : Bin K) (Y : Fin 2 → Bin K) (d m : ℕ)
    (u : Fin 2 →₀ ℕ) (c : K) :=
  H ^ (u.degree-m) * (C c * Y 0 ^ u 0 * Y 1 ^ u 1 * Image.V x 0 ^ (d-u.degree))

def jetAlong (x : Point K) (H : Bin K) (Y : Fin 2 → Bin K) (d m : ℕ) (f : R K) :=
  ∑ u ∈ f.support, reduced x H Y d m u (f.coeff u)

def Factors (x : Point K) (p : K × K) (H : Bin K) (Y : Fin 2 → Bin K) :=
  ∀ i, pull x (originAt p i) = H * Y i

theorem Factors.centered (l : Factors x₀ p H₀ Y₀) (u : Fin 2 →₀ ℕ)
    (k : m ≤ u.degree) (c : K) (d : ℕ) :
    pull x₀ (Cusp.centered p d u c) = H₀ ^ m * reduced x₀ H₀ Y₀ d m u c := by
  have e : pull x₀ (C c) = C c := (pull x₀).commutes c
  simp only [Cusp.centered,map_mul,map_pow,pull_X,e,reduced,l 0,l 1]
  rw [← mul_assoc (H₀ ^ m),← pow_add,Nat.add_sub_of_le k,degree_eq,pow_add,mul_pow,mul_pow]
  ring

theorem Factors.pullback (l : Factors x₀ p H₀ Y₀) (h : F.IsHomogeneous d)
    (b : affine F ∈ markedIdeal p ^ m) :
    pull x₀ F = H₀ ^ m * jetAlong x₀ H₀ Y₀ d m (shift p (affine F)) := by
  conv_lhs => rw [centered_expand p h,map_sum]
  rw [jetAlong,mul_sum]
  exact sum_congr rfl fun u q => l.centered u (minimum b q) _ _

def branchRay (Y : Fin 2 → Bin K) (z : Fin 2 → K) (i : Fin 2) := eval z (Y i)

theorem trace_value (Y : Fin 2 → Bin K) (x : Point K) (d : ℕ)
    (b : q ∈ markedIdeal p ^ m) (a : eval z H₀ = 0) :
    eval z (jetAlong x H₀ Y d m (shift p q)) =
      eval z (Image.V x 0) ^ (d-m) * eval (branchRay Y z) (top m (shift p q)) := by
  have h : (top m (shift p q)).support ⊆ (shift p q).support := by
    intro i r
    by_contra t
    rw [MvPolynomial.mem_support_iff,top,coeff_homogeneousComponent,notMem_support_iff.mp t] at r
    simp at r
  rw [jetAlong,map_sum,Torsion.eval_larger _ h,mul_sum]
  apply sum_congr rfl
  intro i r
  rcases (minimum b r).eq_or_lt with w|w
  · simp [reduced,top,coeff_homogeneousComponent,w,branchRay]
    ring
  simp [reduced,top,coeff_homogeneousComponent,ne_of_gt w,a,
    zero_pow (show i.degree-m ≠ 0 by omega)]

theorem Factors.tangent (l : Factors x₀ p H₀ Y₀) (f : Equation x₀ F)
    (b : affine F ∈ markedIdeal p ^ 2) (n : H₀ ≠ 0) (a : eval z H₀ = 0)
    (u : eval z (Image.V x₀ 0) ≠ 0) :
    eval (branchRay Y₀ z) (top 2 (shift p (affine F))) = 0 := by
  have v := l.pullback f.degree b
  rw [f.vanishes,eq_comm] at v
  have h := (mul_eq_zero.mp v).resolve_left (pow_ne_zero _ n)
  have e := trace_value Y₀ x₀ 6 b a
  rw [h,map_zero,eq_comm] at e
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ u)

end
end EPI.Incidence.Coble.FastSmooth
