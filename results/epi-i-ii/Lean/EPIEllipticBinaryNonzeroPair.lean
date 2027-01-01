import EPIEllipticBinaryGaussianValue
import EPIEllipticBinaryDominantTerm

/-! No common zero for the two theta functions, without assuming that the argument is integral. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}
variable {Y : (LaurentSeries K)ˣ} {r : ℤ} {u : ℤ → LaurentSeries K}


def fibrePair (t : ℕ) (Y : L₀ˣ) (a : ℤ) := ∑' d, fibreTerm t Y a d

theorem pair_nowhere_zero (q : 0 < t) (Y : L₀ˣ) :
    fibrePair t Y 0 ≠ 0 ∨ fibrePair t Y 1 ≠ 0 := by
  obtain ⟨d,k⟩ := gaussian_centre q Y.val.order
  have h (a : ℤ) (e : Even (d-a)) : fibrePair t Y a ≠ 0 := by
    obtain ⟨w,p⟩ := fibre_order t Y e
    apply dominant_sum (fibre_summable q Y a) w
    intro z u n
    have h := fibre_supported u
    rw [p,(fibre_order t Y h).2]
    apply k z _ n
    rw [Int.even_iff] at e h ⊢
    omega
  by_cases b : Even (d-0)
  · exact Or.inl (h 0 b)
  exact Or.inr (h 1 (by rw [Int.even_iff] at b ⊢;omega))

end
end EPI.Elliptic.Binary
