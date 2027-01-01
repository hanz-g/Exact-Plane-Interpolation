import EPIPaperIActualInitialWeightPulledReesSymmetric

/-! Typed native section operands for the actual weighted-layer proof.
The product-layer map and readback are already verified; this file
only binds their exact original sections as reusable rigid arguments. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open AlgebraicGeometry CategoryTheory Limits
open EPIPaperI.ActualInitialWeightRees
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X G : Scheme.{u}}

/-- Freeze the native degree-m word in the actual ambient numerator. -/
def nativeWeightedReesNumerator (K : X.IdealSheafData) (V : X.Opens) (m : ℕ)
    (s : Fin m → Γ(K.reesAlgebra.obj.X 1,V)) : Γ((K^m).sheaf,V) :=
  (eqToHom (congrFun K.reesAlgebra_obj_X m)).app V (nativeReesWord K V m s m)

/-- Freeze the exact symmetric word as a section of the actual pushed
native source. This typed definition is only for assembling the original
weighted layer map without re-elaborating the dependent Rees telescope. -/
def nativeWeightedSymWord (j : G ⟶ X) (K : X.IdealSheafData)
    (V : X.Opens) (m : ℕ) (s : Fin m → Γ(K.reesAlgebra.obj.X 1,V)) :
    Γ((Scheme.Modules.pushforward j).obj (nativePulledReesSymPower j K m),V) :=
  (nativePulledReesSymDegreeIso j K m).hom.app (j ⁻¹ᵁ V)
    (nativePulledReesSymWord j K V (j ⁻¹ᵁ V) le_rfl m s m)

theorem actual_native_weighted_sym_word_on_product_layer
    (j : G ⟶ X) [IsClosedImmersion j] (K : X.IdealSheafData)
    (V : X.Opens) (m : ℕ) (s : Fin m → Γ(K.reesAlgebra.obj.X 1,V)) :
    Scheme.Modules.Hom.app (actual_native_pulled_rees_sym_layer_map j K m) V
      (nativeWeightedSymWord j K V m s) =
      (cokernel.π ((j.ker*K^m).sheafHomOfLE (nativeIdealProductLE j K m))).app V
        (nativeWeightedReesNumerator K V m s) :=
  actual_native_pulled_rees_sym_layer_word j K V m m s

end
end EPIPaperI.ActualInitialWeightIdeals
