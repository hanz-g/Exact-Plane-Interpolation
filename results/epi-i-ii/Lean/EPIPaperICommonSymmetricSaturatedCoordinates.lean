import EPIPaperICommonSymmetricSaturatedProduct
import EPIPaperICommonSymmetricFrameIso

/-! The two successive weights coincide exactly, for every ideal power and in all adapted frames -/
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


theorem sat_inserted_coords (h : IsAffineOpen U) {b : Pair V U} {e : LineFrame D.obj U}
    (d : j.app U e.section₀ = b false) (l : LineFrame T U)
    (s : Γ(symPow V m ⊗ (D.obj ⊗ T),⊤)) :
    coords h b l ((satInsert j m T).app ⊤ s) = appendZero (coords h b (Lift.together e l) s) := by
  apply (LinearEquiv.symm_apply_eq (localForm h b l (m+1))).mpr
  rw [← Hom.naturality_apply,← reconstruct h b (Lift.together e l) s,sat_apply,
    sat_mul h d,multiply]
  rfl

theorem sat_insert_iff (j : D.obj ⟶ V) (q : V ⟶ M.obj) (I : X.IdealSheafData)
    {u : ℕ → ℕ} (d : Monotone u) (s : Γ(symPow V m ⊗ (D.obj ⊗ T),⊤)) :
    (satInsert j m T).app ⊤ s ∈ weighted j q I u (m+1) T ↔
      s ∈ weighted j q I u m (D.obj ⊗ T) := by
  constructor
  · intro r U h e b a t
    let g := t.via (β_ D.obj T)
    obtain ⟨x,hx⟩ := (twistFrame T e).surjective g.section₀
    let l := e.untwist g x hx
    have p := r U h e b a l
    rw [sat_inserted_coords h a.includes,flag,append_filtered] at p
    exact (restrict_test (𝟙 U) h h a a (Lift.together e l) t I d s).mpr
      (restrict_flag I (𝟙 U) h h p)
  · intro r U h e b a l
    rw [sat_inserted_coords h a.includes,flag,append_filtered]
    exact r U h e b a (Lift.together e l)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
