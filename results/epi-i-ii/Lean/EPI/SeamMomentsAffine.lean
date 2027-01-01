import EPI.SeamSpliceResult

/-! Unnormalized central moments without division. The two covariance identities hold over any commutative ring. -/
namespace EPI.Incidence.Coble.Moments
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastSmooth EPI.Incidence.Coble.FastContacts
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} [Fintype ι] {f g : ι → A} {a b : A} {x : Point K}
variable {e : FieldOfDefinition →+* K} {n : ℕ}

def centered (f : ι → A) (i : ι) := (Fintype.card ι : A)*f i - ∑ j, f j
def moment (f : ι → A) (n : ℕ) := ∑ i, (centered f i)^n

theorem centered_map (σ : A →+* B) (f : ι → A) (i : ι) :
    σ (centered f i) = centered (σ ∘ f) i := by
  simp only [centered,map_sub,map_mul,map_natCast,map_sum,Function.comp_apply]

theorem moment_map (σ : A →+* B) (f : ι → A) (n : ℕ) :
    σ (moment f n) = moment (σ ∘ f) n := by
  simp only [moment,map_sum,map_pow,centered_map]

theorem centered_affine (f : ι → A) (a b : A) (i : ι) :
    centered (fun j => a * f j + b) i = a * centered f i := by
  rw [centered,centered,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem moment_affine (f : ι → A) (a b : A) (n : ℕ) :
    moment (fun j => a*f j + b) n = a^n * moment f n := by
  simp only [moment,centered_affine,mul_pow,mul_sum]

theorem centered_perm (f : ι → A) (u : Equiv.Perm ι) (i : ι) :
    centered (f ∘ u) i = centered f (u i) := by
  simp only [centered,Function.comp_apply,Equiv.sum_comp]

theorem moment_perm (f : ι → A) (u : Equiv.Perm ι) (n : ℕ) :
    moment (f ∘ u) n = moment f n := by
  simp only [moment,centered_perm]
  exact Equiv.sum_comp u (fun i => centered f i ^ n)
end
end EPI.Incidence.Coble.Moments
