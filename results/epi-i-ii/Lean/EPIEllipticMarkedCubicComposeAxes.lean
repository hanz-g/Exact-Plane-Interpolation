import EPIEllipticMarkedCubicAffineChartLift

/-! Composition on variables is contravariant to the action on equations. The original unit is used only once. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
  (c : VariableChange R) (Z X Y : R)
variable (g : Axes R)
variable {S : Type*} [CommRing S] (φ : R →+* S)

def Axes.thenChange (c : VariableChange R) : Axes R := ⟨g.change*c,g.lead⟩

theorem Axes.then_point :
    (g.thenChange c).first Z X = xChange c Z (g.first Z X) ∧
    (g.thenChange c).second Z X Y = yChange c Z (g.first Z X) (g.second Z X Y) := by
  simp only [Axes.first_eq,Axes.second_eq,thenChange,VariableChange.mul_def,xChange,yChange,
    Units.val_mul]
  constructor <;> ring

theorem Axes.then_equation (Q : WeierstrassCurve S) (δ : Fin 6 → R)
    (e : c.map φ • Q = (g.change⁻¹ • curve δ).map φ) :
    (g.thenChange c).change.map φ • Q = (curve δ).map φ := by
  change VariableChange.mapHom φ (g.change*c) • Q = _
  rw [map_mul,mul_smul]
  change g.change.map φ • (c.map φ • Q) = _
  rw [e,map_variableChange,smul_inv_smul]

end
end EPI.Elliptic.MarkedCubic
