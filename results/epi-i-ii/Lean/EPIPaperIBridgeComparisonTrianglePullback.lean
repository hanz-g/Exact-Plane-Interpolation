import EPIPaperIBridgeComparisonParameterDeterminant

/-! Functorial comparison along two paths to the base of a blowup -/
namespace EPI.Incidence.Coble.TwoWeights.BridgeComparison
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
variable {X Y Z S C B : Scheme.{u}} {p : Y ⟶ X} {s : Z ⟶ Y} {b : Z ⟶ X}
    {v : B ⟶ X} {w : B ⟶ Y} {t : B ⟶ Z} {M N : X.Modules}
local notation "pb" => Scheme.Modules.pullback

def via (e : b = s ≫ p) (M : X.Modules) :
    (pb b).obj M ≅ (pb s).obj ((pb p).obj M) :=
  (pullbackCongr e).app M ≪≫ ((pullbackComp s p).app M).symm

theorem via_map (e : b = s ≫ p) (f : M ⟶ N) :
    (via e M).hom ≫ (pb s).map ((pb p).map f) = (pb b).map f ≫ (via e N).hom := by
  subst b
  exact ((pullbackComp s p).inv.naturality f).symm

theorem via_assoc (e : b = s ≫ p) (d : v = t ≫ b) (c : w = t ≫ s)
    (u : v = w ≫ p) (M : X.Modules) :
    (via d M).hom ≫ (pb t).map (via e M).hom =
      (via u M).hom ≫ (via c ((pb p).obj M)).hom := by
  subst e d c
  simpa [via,pullbackCongr] using
    pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app t s p M

theorem via_refl (s : Z ⟶ Y) (p : Y ⟶ X) (M : X.Modules) :
    (via (rfl : s ≫ p = s ≫ p) M).hom = (pullbackComp s p).inv.app M := by
  simp [via,pullbackCongr]

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
