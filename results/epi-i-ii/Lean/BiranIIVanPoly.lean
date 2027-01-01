import BiranIIValueProduct
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum

/-! Ideals of plane functions defined by their restrictions to all
    affine parameter lines. -/
namespace BiranII
open Polynomial
noncomputable section
variable {K : Type*} [Field K] {f g : K × K → K} {p : K × K} {n : ℕ}

theorem vanishes_add (hf : vanishes n p f) (hg : vanishes n p g) :
    vanishes n p (f+g) := by
  intro w
  obtain ⟨F,hF,a⟩ := hf w
  obtain ⟨G,hG,b⟩ := hg w
  exact ⟨F+G,fun t => by rw [eval_add,hF,hG,Pi.add_apply],dvd_add a b⟩

theorem vanishes_left (hf : vanishes n p f) (hg : finitePlane g) :
    vanishes n p (f*g) := by
  obtain ⟨d,c,rfl⟩ := hg
  intro w
  obtain ⟨F,hF,a⟩ := hf w
  exact ⟨F * planeLine p w c,fun t => by rw [eval_mul,hF,planeLine_eval,Pi.mul_apply],
    dvd_mul_of_dvd_left a _⟩

theorem vanishes_power (hf : finitePlane f) (h : f p = 0) (n : ℕ) :
    vanishes n p (f^n) := by
  obtain ⟨d,c,rfl⟩ := hf
  intro w
  have hd : X ∣ planeLine p w c := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero,planeLine_eval,zero_smul,add_zero]
    exact h
  exact ⟨planeLine p w c ^ n,fun t => by rw [eval_pow,planeLine_eval,Pi.pow_apply],
    pow_dvd_pow_of_dvd hd _⟩

theorem vanishes_zero (p : K × K) (n : ℕ) : vanishes n p 0 :=
  fun _ => ⟨0,fun _ => by rw [eval_zero,Pi.zero_apply],dvd_zero _⟩

theorem vanishes_high (hf : vanishes n p f) (m : ℕ) :
    vanishes n p (1 - (1-f)^m) := by
  intro w
  obtain ⟨F,hF,a⟩ := hf w
  refine ⟨1-(1-F)^m,fun t => by simp only [eval_sub,eval_one,eval_pow,hF,Pi.sub_apply,
    Pi.one_apply,Pi.pow_apply],a.trans ?_⟩
  simpa only [sub_sub_cancel] using one_sub_dvd_one_sub_pow (1-F) m

theorem vanishes_delta (f : K × K → K) (hf : finitePlane f) {q : K × K}
    (h : f p = 1) (h' : f q = 0) (m n : ℕ) :
    ∃ g : K × K → K, finitePlane g ∧ vanishes m p (1-g) ∧ vanishes n q g := by
  let g := 1-f^n
  have hg : finitePlane g := finite_plane_sub (finite_const _) (finite_plane_pow hf n)
  have hz : g p = 0 := by simp [g,h]
  refine ⟨1-g^m,finite_plane_sub (finite_const _) (finite_plane_pow hg m),?_,
    vanishes_high (vanishes_power hf h' n) m⟩
  rw [sub_sub_cancel]
  exact vanishes_power hg hz m

end
end BiranII
