import EPIEllipticMarkedCubicCoefficientChange
import Mathlib.RingTheory.PowerSeries.Basic

/-! The triangular transformation respects the entire germ, its constant terms, and the homogeneous equation. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
  (c : VariableChange R) (Z X Y : R)
variable (g : Axes R)
open PowerSeries
local notation "PS" => PowerSeries R


theorem Axes.disc (z x y : PowerSeries R) (d : Fin 6 → R) (hl : (g.lead:R) = d 5)
    (he : g.change • W = curve d) :
    form (W.map C) z (g.first z x) (g.second z x y) = 0 ↔
      raw (C ∘ d) z x y = 0 := by
  have h := g.extended W (C : R →+* PS) z x y d hl he
  unfold first second at h ⊢
  rw [g.map_xUnit,g.map_yUnit] at h
  simp only [smul_eq_mul] at h
  simp only [PowerSeries.smul_eq_C_mul,map_mul]
  exact h

theorem Axes.point (z x y : PowerSeries R) (a b : R) (hx : constantCoeff x = a * constantCoeff z)
    (hy : constantCoeff y = b * constantCoeff z) :
    constantCoeff (g.first z x) = g.first 1 a * constantCoeff z ∧
      constantCoeff (g.second z x y) = g.second 1 a b * constantCoeff z := by
  unfold first second
  simp only [map_add,constantCoeff_smul,smul_eq_mul]
  rw [hx,hy]
  constructor <;> ring

end
end EPI.Elliptic.MarkedCubic
