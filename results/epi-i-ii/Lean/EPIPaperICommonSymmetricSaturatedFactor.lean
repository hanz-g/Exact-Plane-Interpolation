import EPIPaperICommonSymmetricSaturatedBinary

/-! The actual line factor gives the monic slope factor, and any such formal divisibility kills the global quotient -/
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

open Branch EPI.MovingZero
open scoped Polynomial
variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
variable {I I₀ : X.IdealSheafData} {u₀ : ℕ → ℕ}
variable (τ : AtTrace (K:=K) I₀ K)
  (hQ : τ.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ U)
  (h : IsAffineOpen U) (b : Pair V U) (l : LineFrame L.obj U)
attribute [local instance] openAlgebra

variable (e : LineFrame D.obj U) (r : Γ(X,U))
  (k : j.app U e.section₀ = b true - r • b false)


include k in
theorem native_insert (s : Γ(symPow V m ⊗ (D.obj ⊗ L.obj),⊤)) :
    actualNativeFormalBinary τ hQ h b l (m+1) ((satInsert j m L.obj).app ⊤ s) =
      (Polynomial.X - Polynomial.C (τ.read hQ r)) *
        actualNativeFormalBinary τ hQ h b (Lift.together e l) m s := by
  rw [native_as_form,native_as_form]
  exact sat_product_form h b e l r k s _ _

include z k in
theorem native_line [IsIntegral X] [QuasiSeparatedSpace X] (s : Γ(symPow V m ⊗ L.obj,⊤))
    (p : Polynomial.X - Polynomial.C (τ.read hQ r) ∣ actualNativeFormalBinary τ hQ h b l m s) :
    (project q m L.obj).app ⊤ s = 0 := by
  have v := Polynomial.dvd_iff_isRoot.mp p
  rw [Polynomial.IsRoot.def,native_at_slope] at v
  have f : form (.id _) 1 r (coords h b l s) = 0 := τ.injective hQ (v.trans (map_zero _).symm)
  have y : q.app U (b true) = r • q.app U (b false) := by
    have w : q.app U (j.app U e.section₀) = 0 := by
      change (j ≫ q).app U _ = _
      rw [z]
      rfl
    rw [k] at w
    change ((sectionsFunctor U).map q).hom (b true - r • b false) = 0 at w
    rw [map_sub,_root_.map_smul] at w
    exact sub_eq_zero.mp w
  apply line_detects (topLine M L m) U.leTop ⟨⟨_,hQ⟩⟩
  change (symPow M.obj m ⊗ L.obj).presheaf.map U.leTop.op _ =
    (symPow M.obj m ⊗ L.obj).presheaf.map U.leTop.op 0
  rw [map_zero]
  rw [project_at h b l s,slope_zero b ((sectionsFunctor U).map q) r y _ f,map_zero]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
