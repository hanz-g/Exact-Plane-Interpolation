import EPICobleVeryGeneralCountablePolynomialAvoidance
import EPIPlaneSymbolIncidence
/-! Regular maps on an affine parameter space with values in an arbitrary vector space. -/
namespace EPI.VaryingRows
noncomputable section
set_option autoImplicit false
open Module LinearMap MvPolynomial
universe u v w z
variable {K : Type u} [Field K] {ι : Type v}
variable {V : Type w} [AddCommMonoid V] [Module K V] {W : Type z} [AddCommMonoid W] [Module K W]

/-- A finite linear combination of fixed vectors with polynomial coefficients.
No dimension condition on the value space. -/
inductive Regular : ((ι → K) → V) → Prop
  | fixed (v : V) : Regular (fun _ => v)
  | add {f g : (ι → K) → V} : Regular f → Regular g → Regular (fun x => f x + g x)
  | scale (p : MvPolynomial ι K) {f : (ι → K) → V} :
      Regular f → Regular (fun x => eval x p • f x)

namespace Regular
variable {f : (ι → K) → V}

theorem linear (h : Regular f) (L : V →ₗ[K] W) : Regular (fun x => L (f x)) := by
  induction h with
  | fixed v => exact fixed _
  | add _ _ r s => simp only [map_add]; exact add r s
  | scale p _ r => simp only [map_smul]; exact scale p r

theorem apply {g : (ι → K) → K} (h : Regular g) :
    ∃ p : MvPolynomial ι K, ∀ x, eval x p = g x := by
  induction h with
  | fixed v => exact ⟨C v,fun _ => eval_C _⟩
  | add _ _ r s =>
    obtain ⟨p,hp⟩ := r
    obtain ⟨q,hq⟩ := s
    exact ⟨p+q,fun x => by rw [map_add,hp,hq]⟩
  | scale p _ r =>
    obtain ⟨q,hq⟩ := r
    exact ⟨p*q,fun x => by simp only [map_mul,hq,smul_eq_mul]⟩

theorem variableAt (i : ι) : Regular (fun x : ι → K => x i) := by
  simpa only [eval_X,smul_eq_mul,mul_one] using
    scale (X i : MvPolynomial ι K) (fixed (1 : K))

theorem sum {J : Type*} (s : Finset J) (g : J → (ι → K) → V)
    (h : ∀ i, Regular (g i)) : Regular (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact fixed _
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact add (h k) ih

end Regular

end
end EPI.VaryingRows
