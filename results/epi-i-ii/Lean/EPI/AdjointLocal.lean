import EPI.AdjointInequality

/-! One local upper certificate consists of two ideals supported at the
same point, an inclusion of their product, and a bound on the two traces. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

variable {ι : Type*} {x y : K × K} {A B : Ideal (R K)} {c e : ℕ}

def AtPoint (x : K × K) (A : Ideal (R K)) : Prop :=
  ∃ m : ℕ, markedIdeal x ^ m ≤ A

theorem AtPoint.finite (a : AtPoint x A) : Module.Finite K (R K ⧸ A) := by
  obtain ⟨m,h⟩ := a
  let _ := Module.Finite.equiv (quotientJet x m).symm
  exact cofinite h

theorem AtPoint.coprime (a : AtPoint x A) (b : AtPoint y B) (t : x ≠ y) :
    IsCoprime A B := by
  obtain ⟨n,l⟩ := a
  obtain ⟨m,j⟩ := b
  obtain ⟨u,h,v,i,r⟩ := Ideal.isCoprime_iff_exists.mp
    (show IsCoprime (markedIdeal x^n) (markedIdeal y^m) from (marked_coprime t).pow)
  exact Ideal.isCoprime_iff_exists.mpr ⟨u,l h,v,j i,r⟩

def LocalBound (x : K × K) (A : Ideal (R K)) (f : R K) (c e : ℕ) : Prop :=
  ∃ B C : Ideal (R K), AtPoint x B ∧ AtPoint x C ∧
    (∀ u ∈ B, ∀ v ∈ C, u*v ∈ A) ∧
    colength (traceIdeal B f) + colength (traceIdeal C f) + e ≤ c

variable (p : ι → K × K) (I : ι → Ideal (R K))

theorem separate_ideals (hp : Function.Injective p) (h : ∀ i, AtPoint (p i) (I i)) :
    Separated I := fun i j x => (h i).coprime (h j) (hp.ne x)

variable [Fintype ι]

theorem finite_all (hp : Function.Injective p) (h : ∀ i, AtPoint (p i) (I i)) :
    Module.Finite K (R K ⧸ ⨅ i, I i) := by
  let _ : ∀ i, Module.Finite K (R K ⧸ I i) := fun i => (h i).finite
  exact finite_inf I (separate_ideals p I hp h)

end
end EPI.Adjoint
