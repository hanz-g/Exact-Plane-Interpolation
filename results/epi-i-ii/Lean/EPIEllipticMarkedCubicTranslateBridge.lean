import EPIEllipticMarkedCubicContactChart

/-! Center the original six-coefficient chart at the contracted point of the bridge. The lifts of its two affine coordinates may be arbitrary. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve PowerSeries
variable {K : Type*} [Field K]
local notation "P" => PowerSeries K
variable (W : WeierstrassCurve (PowerSeries K))
variable {R : Type*} [CommRing R] [IsDomain R]
variable (δ : Fin 6 → PowerSeries K) (l : IsUnit (δ 5))

def toOrigin (r s : P) : VariableChange P := ⟨1,r,0,s⟩

omit [IsDomain R] in
theorem center_chart (φ : PowerSeries K →+* R) (r s : P) (x y : R)
    (h : raw (φ ∘ δ) 1 (x+φ r) (y+φ s) = 0) :
    ((toOrigin (δ 5*r) (δ 5*s) • curve δ).map φ).toAffine.Equation
      (φ (δ 5)*x) (φ (δ 5)*y) := by
  rw [← map_variableChange,affine_iff,← change_iff]
  have n := primitive (1:R) (x+φ r) (y+φ s) (φ ∘ δ)
  rw [h,mul_zero] at n
  simp only [Function.comp_apply] at n
  rw [map_curve]
  simp only [xChange,yChange,toOrigin,VariableChange.map,Units.val_one,
    map_one,map_zero,map_mul,
    one_pow,one_mul,zero_mul,mul_one,add_zero]
  simpa only [mul_add] using n

end
end EPI.Elliptic.MarkedCubic
