import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.Modules.Sections
import EPILinearEquivCokernelOfSquare

/-! Ordinary pushforward preserves the exact same global sections and the same ground action.
This source has no derived imports. The resulting quotient comparison uses the genuine two named
maps, not a dimension comparison between arbitrary vector spaces. -/
namespace BiranII.NativePushforwardGlobalSectionsCokernel
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open EPILinearEquivCokernelOfSquare
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

variable (k : Type u) [CommRing k] {X Y : Scheme.{u}}
variable [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of k))]

def nativeActualGroundSectionsMap {M N : X.Modules} (f : M ⟶ N) :
    Γ(M,⊤) →ₗ[k] Γ(N,⊤) where
  toFun := f.app ⊤
  map_add' := (f.val.app (op ⊤)).hom.map_add
  map_smul' r s := by
    change f.app ⊤ (r • s) = r • f.app ⊤ s
    rw [base_smul_globalSections,base_smul_globalSections]
    exact (f.val.app (op ⊤)).hom.map_smul (baseRingToGlobalSections k X r) s

def nativeActualPushforwardGlobalSectionsEquiv
    (p : X ⟶ Y) [p.IsOver (Spec (CommRingCat.of k))] (M : X.Modules) :
    Γ((pushforward p).obj M,⊤) ≃ₗ[k] Γ(M,⊤) where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r s := by
    rw [base_smul_globalSections_eq_baseRingToStructurePresheaf_smul]
    exact (pushforward_baseRingToStructurePresheaf_smul k p M ⊤ r s).trans
      (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul k X M r s).symm

theorem actual_native_pushforward_global_sections_natural
    (p : X ⟶ Y) [p.IsOver (Spec (CommRingCat.of k))]
    {M N : X.Modules} (f : M ⟶ N) (s : Γ((pushforward p).obj M,⊤)) :
    nativeActualPushforwardGlobalSectionsEquiv k p N
        (nativeActualGroundSectionsMap k ((pushforward p).map f) s) =
      nativeActualGroundSectionsMap k f (nativeActualPushforwardGlobalSectionsEquiv k p M s) :=
  rfl

def actualNativePushforwardGlobalSectionsCokernel
    (p : X ⟶ Y) [p.IsOver (Spec (CommRingCat.of k))]
    {M N : X.Modules} (f : M ⟶ N) :
    (Γ((pushforward p).obj N,⊤) ⧸ LinearMap.range
      (nativeActualGroundSectionsMap k ((pushforward p).map f))) ≃ₗ[k]
    (Γ(N,⊤) ⧸ LinearMap.range (nativeActualGroundSectionsMap k f)) :=
  linearCokernelEquivOfSquare (nativeActualGroundSectionsMap k ((pushforward p).map f))
    (nativeActualGroundSectionsMap k f) (nativeActualPushforwardGlobalSectionsEquiv k p M)
      (nativeActualPushforwardGlobalSectionsEquiv k p N)
      (actual_native_pushforward_global_sections_natural k p f)

end
end BiranII.NativePushforwardGlobalSectionsCokernel
