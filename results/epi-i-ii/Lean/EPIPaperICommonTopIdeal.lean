import EPIPaperICommonTopCut

/-! After multiplying by an ideal sheaf all affine linear readings lie in the ideal. No freeness is needed here. -/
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
variable {X : Scheme.{u}} {D V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {M L : InvertibleSheaf X} {j : 𝟙_ X.Modules ⟶ V} {π : V ⟶ M.obj} {z : j ≫ π = 0}

variable {K S : Type u} [Field K] [Field S] [Algebra K S] [X.Over (Spec (.of K))]
  {I : X.IdealSheafData} {u₀ : ℕ → ℕ}
attribute [local instance] openAlgebra

open Hartogs


theorem ideal_read [T.IsQuasicoherent] (I : X.IdealSheafData) (h : IsAffineOpen U)
    (f : Γ(T,U) →ₗ[Γ(X,U)] Γ(X,U)) (s : Γ(T ⊗ I.sheaf,U)) :
    f ((includeIdeal T I).app U s) ∈ I.ideal ⟨U,h⟩ := by
  let u := Functor.LaxMonoidal.μ (sectionsFunctor U) T I.sheaf
  obtain ⟨y,rfl⟩ := (bijective_μ_sectionsFunctor T I.sheaf h).surjective s
  induction y using TensorProduct.inductionOn with
  | add a b ha hb =>
    erw [map_add, map_add ((includeIdeal T I).app U).hom, f.map_add]
    exact Ideal.add_mem _ ha hb
  | tmul x z =>
    let r : Γ(X,U) := I.sheafι.app U z
    have q : r ∈ I.ideal ⟨U,h⟩ := I.sections_eq_ideal ⟨U,h⟩ ▸ I.sheafι_app_mem U z
    have t : (includeIdeal T I).app U (u (x ⊗ₜ[Γ(X,U)] z)) = r • x :=
      (congrArg ((ρ_ T).hom.app U)
        (whiskerLeft_app_tmulRight T I.sheafι (U:=U) z x)).trans
          (rightUnitor_hom_app_tmulRight T (U:=U) _ _)
    change f ((includeIdeal T I).app U (u _)) ∈ _
    erw [t, f.map_smul,smul_eq_mul]
    exact Ideal.mul_mem_right _ _ q

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
