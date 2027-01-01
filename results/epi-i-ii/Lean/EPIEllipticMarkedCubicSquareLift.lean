import EPIEllipticMarkedCubicNodalReading

/-! Take the unique branch of a unit square root with prescribed leading coefficient using the formal inverse of X(X+2a). -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open PowerSeries Binary
variable {K : Type*} [Field K] [CharZero K]
local notation "PS" => PowerSeries K

theorem square_series {t : PS} {a : K} (ha : a ≠ 0)
    (h : constantCoeff t = a^2) :
    ∃ v : PS, constantCoeff v = a ∧ v^2 = t := by
  let f : PS := X * (X + C (2*a))
  have f₀ : constantCoeff f = 0 := by simp [f]
  have f₁ : coeff 1 f ≠ 0 := by
    rw [show (1:ℕ) = 0+1 from rfl]
    simp [f,ha]
  obtain ⟨e,r⟩ := disc_exists f₀ f₁
  have j : HasSubst (t - C (a^2)) := HasSubst.of_constantCoeff_zero (by
    change constantCoeff (t - C (a^2)) = 0
    rw [map_sub,h,constantCoeff_C,sub_self])
  let s : PS →ₐ[K] PS := substAlgHom j
  let g := s.comp e.symm.toAlgHom
  have g₀ : constantCoeff (g X) = 0 := by
    have m : s X ∣ s (e.symm X) := map_dvd s (image_variable e.symm)
    apply X_dvd_iff.mp
    refine dvd_trans ?_ m
    rw [X_dvd_iff]
    change constantCoeff (substAlgHom j X) = _
    rw [substAlgHom_X,map_sub,h,constantCoeff_C,sub_self]
  have s₁ : g f = t - C (a^2) := by
    change s (e.symm f) = _
    rw [← r,AlgEquiv.symm_apply_apply]
    exact substAlgHom_X j
  have c (x : K) : g (C x) = C x := g.commutes x
  refine ⟨g X + C a,by rw [map_add,g₀,constantCoeff_C,zero_add],?_⟩
  unfold f at s₁
  rw [map_mul,map_add,c,map_mul,map_ofNat,map_pow] at s₁
  linear_combination s₁

end
end EPI.Elliptic.MarkedCubic
