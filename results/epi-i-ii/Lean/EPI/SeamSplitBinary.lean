import EPI.SeamNewtonGlue

/-! Polynomial extensionality on one standard chart and the homogeneous product of the eleven linear factors. -/
namespace EPI.Incidence.Coble.SplitSections
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open MvPolynomial Bridge
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] {n m : ℕ}
variable {P Q : Matrix2 K} {F G : Bin K} {e : FieldOfDefinition →+* K}
variable {v : Fin (11+1) → K} {f : Fin 11 → K} {c d : K}

theorem affine_test [Infinite K] (p : F.IsHomogeneous n) (q : G.IsHomogeneous n)
    (t : ∀ z, atPair 1 z F = atPair 1 z G) : F = G := by
  apply mul_left_cancel₀ (show (X 0 : Bin K) ≠ 0 from X_ne_zero _)
  apply pair_ext
  intro a b
  rw [map_mul,map_mul,pair_left]
  by_cases h : a = 0
  · rw [h,zero_mul,zero_mul]
  have y := Bridge.pair_scale p a 1 (b/a)
  rw [t,← Bridge.pair_scale q,mul_one,mul_div_cancel₀ _ h] at y
  exact congrArg (a*·) y

def binary (f : Fin 11 → A) : Bin A :=
  ∏ i, (X 1 - C (f i)*X 0)

theorem binary_value (f : Fin 11 → A) (u v : A) :
    atPair u v (binary f) = productAt f u v := by
  simp only [binary,productAt,map_prod,map_sub,pair_right,map_mul,pair_const,pair_left]

theorem binary_one (f : Fin 11 → A) : atPair 0 1 (binary f) = 1 := by
  simp [binary_value,productAt]
theorem binary_degree (f : Fin 11 → A) : (binary f).IsHomogeneous 11 := by
  have l := IsHomogeneous.prod univ (fun i : Fin 11 => X 1 - C (f i) * X 0 : Fin 11 → Bin A)
    (fun _ => 1) fun _ _ => (isHomogeneous_X A 1).sub ((isHomogeneous_X A 0).C_mul _)
  simpa [binary] using l

end
end EPI.Incidence.Coble.SplitSections
