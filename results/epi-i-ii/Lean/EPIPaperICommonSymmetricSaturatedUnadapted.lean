import EPIPaperICommonSymmetricSaturatedEvaluate
import EPIPaperICommonSymmetricSaturatedKernel

/-! Multiplication in the fixed binary frame at Q, independent of the direction being chosen -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {D M L : InvertibleSheaf X} {j : D.obj ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}

variable [V.IsQuasicoherent]


open TauCeti.AlgebraicGeometry.Scheme.Modules

theorem sat_product_val (j : D.obj ⟶ V) (h : IsAffineOpen U) (b : Pair V U)
    (e : LineFrame D.obj U) (l : LineFrame T U)
    (s : Γ(symPow V m ⊗ (D.obj ⊗ T),⊤)) :
    (write b (m+1) (coords h b l ((satInsert j m T).app ⊤ s))).val =
      (write b m (coords h b (Lift.together e l) s)).val *
        SymmetricAlgebra.ι Γ(X,U) ((sectionsFunctor U).obj V) (j.app U e.section₀) := by
  let A := (sectionsFunctor U).obj V
  let x := write b m (coords h b (Lift.together e l) s)
  let y := (ModuleCat.symmetricPower.iso₁ A).inv (j.app U e.section₀)
  have w := reconstruct h b l ((satInsert j m T).app ⊤ s)
  rw [← Hom.naturality_apply,← reconstruct h b (Lift.together e l) s,sat_apply,
    actual_native_symmetric_line_sheaf_mul_affine] at w
  have w' := (frame V h l (m+1)).injective w
  rw [w']
  exact (ModuleCat.symmetricPower.coe_mul_tmul A x y).trans
    (congrArg (fun z => x.val * z) (ModuleCat.symmetricPower.coe_iso₁_inv_apply A (j.app U e.section₀)))

theorem sat_product_form (h : IsAffineOpen U) (b : Pair V U) (e : LineFrame D.obj U)
    (l : LineFrame T U) (r : Γ(X,U)) (k : j.app U e.section₀ = b true - r • b false)
    (s : Γ(symPow V m ⊗ (D.obj ⊗ T),⊤)) {R : Type v} [CommRing R]
    (φ : Γ(X,U) →+* R) (y : R) :
    form φ 1 y (coords h b l ((satInsert j m T).app ⊤ s)) =
      (y - φ r) * form φ 1 y (coords h b (Lift.together e l) s) := by
  let := φ.toAlgebra
  have p := congrArg (substPair b (1:R) y) (sat_product_val j h b e l s)
  rw [map_mul,k,substPair_line,substPair_value,substPair_value,mul_one,mul_comm] at p
  exact p

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
