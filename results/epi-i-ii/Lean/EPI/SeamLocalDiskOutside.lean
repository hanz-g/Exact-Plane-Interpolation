import EPI.SeamLocalDiskProjection

/-! On the old side away from the seam the original equation itself has an invertible derivative. -/
namespace EPI.Incidence.Coble.LocalDisk
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.MarkedMeet EPI.Incidence.Coble.NodeLocal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge
open EPI.Incidence.Implicit
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ρ : A →+* K} {al : K →+* A}
variable {x y : Fin 2 → A} {z w : Fin 2 → K}
variable {F G : Bin A} {f g : Bin K} {a b c d : A} {I : Ideal A}

variable {m : ℕ} {J : Bin A} {D : Fin (m+1) → Bin A}
variable {h u v : A}

variable {i : Fin 2} {t r : K} {s : A} {E : Fin (m+1) → Bin K}

variable {σ : A →+* B} {τ : B →+* K}

def original (J : Bin A) (D : Fin (m+1) → Bin A) (h : A) :=
  atPair J (C h) (Seam.polynomial D)

theorem original_map (k : ρ h = 0) (J : Bin A) (D : Fin (m+1) → Bin A) :
    MvPolynomial.map ρ (original J D h) =
      MvPolynomial.map ρ (D 0) * MvPolynomial.map ρ J ^ m := by
  rw [original,eval_poly,map_sum,sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [map_mul,map_pow,map_C,k,map_zero,zero_pow (by simpa using hj : j.val ≠ 0),mul_zero]
  exact fun h => (h (mem_univ _)).elim

theorem old_partial (g₀ : eval z g = 0) (b : good z i g) (u : eval z f ≠ 0) (m : ℕ) :
    good z i (g*f^m) := by
  rw [good,pderiv_mul,map_add,map_mul,map_mul,g₀,zero_mul,add_zero,map_pow]
  exact mul_ne_zero b (pow_ne_zero _ u)

theorem minor (b : good z i f) : Independent z f (X i) := by
  fin_cases i <;> simpa [Independent,detRows,rowAt,good] using b

theorem old_slice (l : Thick ρ al) (k : ρ h = 0) (r : ρ a = z i)
    (u : eval z (MvPolynomial.map ρ J) ≠ 0)
    (g₀ : eval z (MvPolynomial.map ρ (D 0)) = 0) (b : good z i (MvPolynomial.map ρ (D 0))) :
    ∃! x, ρ ∘ x = z ∧ eval x (original J D h) = 0 ∧ x i = a := by
  have d : Independent z (MvPolynomial.map ρ (original J D h)) (MvPolynomial.map ρ (X i)) := by
    rw [map_X,original_map k]
    exact minor (old_partial g₀ b u m)
  have e : ρ 0 = eval z (MvPolynomial.map ρ (original J D h)) := by
    rw [original_map k,map_mul,g₀,zero_mul,map_zero]
  have p : ρ a = eval z (MvPolynomial.map ρ (X i)) := by rw [map_X,eval_X,r]
  simpa only [eval_X] using inverse l d e p

end
end EPI.Incidence.Coble.LocalDisk
