import EPI.PlaneBlowupRees

/-! Clear the slope denominator on the source. The resulting polynomial has no ambiguity since the original base ring embeds in the Rees chart. -/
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
open EPIOneMarkedRees.Overlap.Fractions HomogeneousLocalization

theorem clears (p : K × K) (i : Fin 2) (z : R K) :
    ∃ n : ℕ, ∃ q : R K, X 0 ^ n * z = blow p i q := by
  induction z using MvPolynomial.induction_on with
  | C x => exact ⟨0,C x,by rw [pow_zero,one_mul,blow_C]⟩
  | add x y l r =>
    obtain ⟨m,f,h⟩ := l
    obtain ⟨n,g,k⟩ := r
    let a := markedGenerator p i
    refine ⟨m+n,a^n*f + a^m*g,?_⟩
    rw [pow_add,mul_add,map_add,map_mul,map_mul,map_pow,map_pow,← h,← k]
    unfold a
    rw [axis_image]
    ring
  | mul_X z k h =>
    obtain ⟨n,f,l⟩ := h
    fin_cases k
    · refine ⟨n,f*markedGenerator p i,?_⟩
      rw [← mul_assoc,l,map_mul,axis_image]
      rfl
    refine ⟨n+1,f*markedGenerator p i.rev,?_⟩
    change X 0 ^ (n+1) * (z * X 1) = _
    rw [pow_succ,map_mul,other_image,← l]
    ring

theorem native_inj (p : K × K) (i : Fin 2) : Function.Injective (native p i) := by
  rw [injective_iff_map_eq_zero]
  intro z h
  obtain ⟨n,q,l⟩ := clears p i z
  have w : nativeCoeff p i q = 0 := by
    rw [← native_pull,← l,map_mul,h]
    exact mul_zero (native p i (X 0 ^ n))
  have t := native_injective p i (w.trans (map_zero _).symm)
  rw [t,map_zero] at l
  exact (mul_eq_zero.mp l).resolve_left (pow_ne_zero n (X_ne_zero _))

theorem native_factor (i : Fin 2) (b : q ∈ markedIdeal p ^ m) :
    nativeCoeff p i q = radial p i ^ m * native p i (strict p i m q) := by
  rw [← native_pull,strict_factor i b,map_mul,map_pow,native_r]

end
end EPI.Incidence.Coble.PlaneBlowup
