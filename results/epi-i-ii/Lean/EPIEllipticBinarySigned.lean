import EPIEllipticBinaryConvolution

/-! Signed Chebyshev coefficients on the fibre, with the doubled constant retained temporarily. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
variable {R : Type*} [CommRing R]


def tr (x : R) (d : ℤ) := tracePoly x d.natAbs

theorem tr_neg (x : R) (d : ℤ) : tr x (-d) = tr x d := by
  simp only [tr,Int.natAbs_neg]

theorem tr_step (x : R) (d : ℤ) : tr x (d+1) + tr x (d-1) = x * tr x d := by
  unfold tr
  rcases lt_trichotomy d 0 with l|l|l
  · obtain ⟨i,e₁,e₂,e₃⟩ : ∃ i : ℕ, (d+1).natAbs = i ∧
        (d-1).natAbs = i+2 ∧ d.natAbs = i+1 := ⟨(d+1).natAbs,rfl,by omega,by omega⟩
    rw [e₁,e₂,e₃,tracePoly]
    ring
  · subst d
    change x + x = x * 2
    ring
  obtain ⟨i,e₁,e₂,e₃⟩ : ∃ i : ℕ, (d-1).natAbs = i ∧
        (d+1).natAbs = i+2 ∧ d.natAbs = i+1 := ⟨(d-1).natAbs,rfl,by omega,by omega⟩
  rw [e₁,e₂,e₃,tracePoly]
  ring

end
end EPI.Elliptic.Binary
