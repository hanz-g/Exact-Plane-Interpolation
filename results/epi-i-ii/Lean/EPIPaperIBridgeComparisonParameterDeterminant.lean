import EPIPaperIBridgeComparisonOldQuotientAfterPullback

/-! Eliminate the common parameter with two quotients of the same center ideal -/
namespace EPI.Incidence.Coble.TwoWeights.BridgeComparison
noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
variable {S X C : Scheme.{u}} (k : S ⟶ X) (J : X.IdealSheafData)
variable [IsClosedImmersion k] (h : k.ker ≤ J)
variable (i : C ⟶ S)
local notation "P" => Scheme.Modules.pullback i
open MonoidalCategory
variable {M A B : C.Modules} (x : 𝟙_ C.Modules ⟶ M)
    (p : M ⟶ A) (q : M ⟶ B)

def cross : M ⟶ A ⊗ B :=
  (ρ_ M).inv ≫ (p ⊗ₘ (x ≫ q)) - (λ_ M).inv ≫ ((x ≫ p) ⊗ₘ q)

theorem cross_kills : x ≫ cross x p q = 0 := by
  rw [cross,Preadditive.comp_sub,rightUnitor_inv_naturality_assoc,
    leftUnitor_inv_naturality_assoc,whiskerRight_comp_tensorHom,
    whiskerLeft_comp_tensorHom,unitors_inv_equal,sub_self]

variable (a : 𝟙_ C.Modules ≅ (Scheme.Modules.pullback (i ≫ k)).obj k.ker.sheaf)
local notation "PB" => Scheme.Modules.pullback (i ≫ k)

def parameter (h : k.ker ≤ J) :
    𝟙_ C.Modules ⟶ (PB).obj J.sheaf := a.hom ≫ (PB).map (k.ker.sheafHomOfLE h)

include a in
theorem elimination (p : (PB).obj J.sheaf ⟶ A) (q : (PB).obj J.sheaf ⟶ B) :
    ∃ f : (P).obj (J.comap k).sheaf ⟶ A ⊗ B,
      (P).map (J.pullbackSheafHom k) ≫ f =
        (pullbackComp i k).hom.app J.sheaf ≫ cross (parameter k J i a h) p q := by
  apply seam_factor k J h i
  apply (cancel_epi a.hom).mp
  rw [← Category.assoc,comp_zero]
  exact cross_kills _ p q

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
