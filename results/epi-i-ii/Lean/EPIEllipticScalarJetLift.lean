import EPIEllipticScalarResidue

/-! The image on the completed disc depends only on the fibre direction and not on its lift through the base parameter. -/
namespace EPI.Elliptic.Scalar
open Polynomial
set_option autoImplicit false
noncomputable section
variable {K : Type*} [Field K] {n : ℕ} {s : PowerSeries K}
local notation "P₀" => PowerSeries K
local notation "R₀" => Polynomial (PowerSeries K)

open EPI.Incidence.Coble.TwoWeights
variable {u : ℕ → ℕ} {t c b : PowerSeries K}


def test (t c : P₀) (u : ℕ → ℕ) (x : Coords K n) : Prop :=
  ∀ i : Fin (n+1), t^(n-i.val+u i.val) ∣ shift 1 (-c) x i

theorem test_iff (z : t ≠ 0) (c : P₀) (u : ℕ → ℕ) (x : Coords K n) :
    test t c u x ↔ ∃ y : Coords K n, flag t (fun i => u i.val) y ∧ tuple t c y = x := by
  have v := image_iff z c (fun i => u i.val) (degree_binary x)
  simp only [scalarJets,combination_eq,triangular] at v
  refine v.trans ⟨?_,?_⟩
  · rintro ⟨y,⟨p,w⟩,_⟩
    exact ⟨y,p,funext fun i => (tuple_coeff t c y i).symm.trans
      ((congrArg (fun k : R₀ => k.coeff i.val) w).trans (coeff_binary x i))⟩
  rintro ⟨y,p,rfl⟩
  rw [tuple_poly]
  exact ⟨y,⟨p,rfl⟩,fun _ h => project_injective z c h.2⟩

theorem test_add (z : t ≠ 0) (c b : P₀) (h : Monotone u) (x : Coords K n) :
    test t (c+t*b) u x → test t c u x := by
  rw [test_iff z,test_iff z]
  rintro ⟨y,w,rfl⟩
  exact ⟨_,(flag_affine t b y h).mpr w,(lift_shift t c b y).symm⟩

theorem test_congr (z : t ≠ 0) (d : t ∣ b-c) (h : Monotone u) (x : Coords K n) :
    test t b u x ↔ test t c u x := by
  obtain ⟨a,f⟩ := d
  constructor
  · rw [show b = c+t*a from by rw [← f];ring]
    exact test_add z c a h x
  have i := test_add z b (-a) h x
  rwa [show b+t*(-a) = c from by rw [mul_neg,← f];ring] at i

end
end EPI.Elliptic.Scalar
