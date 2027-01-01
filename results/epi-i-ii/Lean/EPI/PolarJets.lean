import EPI.PolarMany

/-! Normalize the leading coefficients by any nonzero constants. For the
selected slots these identities identify the limiting vectors with exactly
the jets whose joint independence was proved by the quotient argument. -/
namespace EPI.Polar
open Matrix Module LinearMap
noncomputable section
set_option autoImplicit false

variable {J : Type*} [Fintype J] [DecidableEq J]

open Filter
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

open EPI.Matching
variable {I : Type*} {x b : I → ℕ}
    {P : I → K → V →ₗ[K] W}
    {v : ∀ i, Fin (b i) → K → W} {f : ∀ i, Fin (b i) → K → Dual K V}

variable {n m : I → ℕ} {P' : ∀ i, Fin (n i) → Dual K V}
    {Q' : ∀ i, Fin (m i) → W} {p : I → K}

def Leading {Z : Type*} [AddCommGroup Z] [Module K Z]
    (y : ∀ i, Fin (b i) → K → Z) (w : ∀ i, Fin (n i) → Z) (l : b ≤ n) (p : I → K) :=
  ∀ i (j : Fin (b i)), ∃ u : Kˣ, y i j 0 = u • jet (w i) (p i) (j.castLE (l i))

theorem Leading.independent {Z : Type*} [AddCommGroup Z] [Module K Z]
    {y : ∀ i, Fin (b i) → K → Z} {w : ∀ i, Fin (n i) → Z}
    {l : b ≤ n} (e : Leading y w l p) (h : x ≤ b)
    (a : LinearIndependent K (series w (h.trans l) p)) :
    LinearIndependent K (fun j => selected h y j 0) := by
  choose u t using e
  let r : Slots x → Kˣ := selected h u
  have eq : (fun j => selected h y j 0) = r • series w (h.trans l) p :=
    funext fun j => t j.1 (j.2.castLE (h j.1))
  rw [eq]
  exact a.units_smul r

variable [Fintype I] [FiniteDimensional K V]

theorem from_jets (e : Expanded P v f) {l : b ≤ n} {r : b ≤ m}
    (u : Leading f P' l p) (w : Leading v Q' r p) (h : x ≤ b)
    (a : LinearIndependent K (series P' (h.trans l) p))
    (c : LinearIndependent K (series Q' (h.trans r) p)) :
    ∀ᶠ t in cofinite, (∑ i, x i) ≤ finrank K (range (scaled x b P t)) :=
  e.bound h (w.independent h c) (u.independent h a)

end
end EPI.Polar
