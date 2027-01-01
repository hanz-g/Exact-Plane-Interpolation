import EPIEllipticMarkedCubicLinearForms

/-! Both weights and the chosen change of coordinates extend functorially to another coefficient ring. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open WeierstrassCurve
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
  (c : VariableChange R) (Z X Y : R)
variable (g : Axes R)
variable {S : Type*} [CommRing S] (φ : R →+* S)

theorem map_curve (d : Fin 6 → R) :
    (curve d).map φ = curve (φ ∘ d) := by
  ext <;> simp only [curve, WeierstrassCurve.map, Function.comp_apply, map_neg, map_mul, map_pow]

def Axes.map : Axes S :=
  ⟨g.change.map φ,Units.map φ.toMonoidHom g.lead⟩

theorem Axes.map_xUnit : ((g.map φ).xUnit:S) = φ (g.xUnit:R) := by
  simp only [Axes.map,xUnit, WeierstrassCurve.VariableChange.map,Units.val_mul,
    Units.val_pow_eq_pow_val,Units.coe_map,MonoidHom.coe_ofClass,map_pow,map_mul,RingHom.coe_toMonoidHom]

theorem Axes.map_yUnit : ((g.map φ).yUnit:S) = φ (g.yUnit:R) := by
  simp only [Axes.map,yUnit, WeierstrassCurve.VariableChange.map,Units.val_mul,
    Units.val_pow_eq_pow_val,Units.coe_map,MonoidHom.coe_ofClass,map_pow,map_mul,RingHom.coe_toMonoidHom]

theorem Axes.extended (z x y : S) (d : Fin 6 → R) (hl : (g.lead:R) = d 5)
    (he : g.change • W = curve d) :
    form (W.map φ) z ((g.map φ).first z x) ((g.map φ).second z x y) = 0 ↔
      raw (φ ∘ d) z x y = 0 := by
  apply (g.map φ).equation _ _ _ _ (φ ∘ d)
  · exact congrArg φ hl
  · change (g.change.map φ) • W.map φ = _
    rw [map_variableChange, he, map_curve]

end
end EPI.Elliptic.MarkedCubic
