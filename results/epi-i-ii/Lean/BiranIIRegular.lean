import BiranIIPath
import Mathlib.Algebra.MvPolynomial.Eval

/-! Scalar and vector-valued polynomials on ordered affine configurations.
    A nonempty principal open set is certified by a polynomial with an
    explicit witness of nonzero evaluation. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K : Type*} [Field K] {ι : Type*}

def components (p : ι → K × K) (i : ι × Bool) : K :=
  if i.2 then (p i.1).1 else (p i.1).2

def scalarRegular (f : (ι → K × K) → K) : Prop :=
  ∃ P : MvPolynomial (ι × Bool) K, ∀ p, MvPolynomial.eval (components p) P = f p

def principalGood (R : (ι → K × K) → Prop) : Prop :=
  ∃ P : MvPolynomial (ι × Bool) K,
    (∃ p, MvPolynomial.eval (components p) P ≠ 0) ∧
    ∀ p, MvPolynomial.eval (components p) P ≠ 0 → R p

theorem reg_const (x : K) : scalarRegular (fun _ : ι → K × K => x) :=
  ⟨MvPolynomial.C x, fun _ => by rw [MvPolynomial.eval_C]⟩

theorem reg_fst (i : ι) : scalarRegular (fun p : ι → K × K => (p i).1) :=
  ⟨MvPolynomial.X (i,true), fun p => by rw [MvPolynomial.eval_X]; rfl⟩

theorem reg_snd (i : ι) : scalarRegular (fun p : ι → K × K => (p i).2) :=
  ⟨MvPolynomial.X (i,false), fun p => by rw [MvPolynomial.eval_X]; rfl⟩

variable {x y : (ι → K × K) → K}

theorem reg_mul (hx : scalarRegular x) (hy : scalarRegular y) :
    scalarRegular (fun p => x p * y p) := by
  obtain ⟨U,hu⟩ := hx
  obtain ⟨V,hv⟩ := hy
  exact ⟨U*V,fun p => by rw [map_mul,hu,hv]⟩

theorem reg_pow (hx : scalarRegular x) (n : ℕ) :
    scalarRegular (fun p => (x p)^n) := by
  obtain ⟨U,hu⟩ := hx
  exact ⟨U^n,fun p => by rw [map_pow,hu]⟩

theorem reg_sum {α : Type*} [Fintype α] {f : α → (ι → K × K) → K}
    (h : ∀ a, scalarRegular (f a)) : scalarRegular (fun p => ∑ a, f a p) := by
  choose P hp using h
  exact ⟨∑ a, P a, fun p => by rw [map_sum]; exact Finset.sum_congr rfl fun a _ => hp a p⟩

variable {W : Type*} [AddCommGroup W] [Module K W]

def vectorRegular (F : (ι → K × K) → W) : Prop :=
  ∀ c : W →ₗ[K] K, scalarRegular (fun p => c (F p))

theorem reg_vector {x : (ι → K × K) → K} (h : scalarRegular x) :
    vectorRegular x := by
  intro c
  have e : (fun p => c (x p)) = fun p => x p * c 1 := by
    funext p
    simpa only [smul_eq_mul,mul_one] using c.map_smul (x p) 1
  rw [e]
  exact reg_mul h (reg_const _)

theorem reg_pi {α : Type*} [Fintype α] {Y : α → Type*}
    [∀ i, AddCommGroup (Y i)] [∀ i, Module K (Y i)]
    {F : (ι → K × K) → ∀ i, Y i} (h : ∀ i, vectorRegular (fun p => F p i)) :
    vectorRegular F := by
  classical
  intro c
  have e (p : ι → K × K) :
      c (F p) = ∑ i, (c.comp (single K Y i)) (F p i) := by
    simp only [comp_apply, ← map_sum,single_apply,Finset.univ_sum_single]
  simp_rw [e]
  exact reg_sum (f := fun i p => (c.comp (single K Y i)) (F p i))
    (fun i => h i _)

end
end BiranII
