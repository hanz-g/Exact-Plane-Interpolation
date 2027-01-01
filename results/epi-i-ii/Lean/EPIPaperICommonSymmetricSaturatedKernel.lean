import EPIPaperICommonSymmetricSaturatedCoordinates

/-! I §6. The kernel at zero is precisely the saturated distinguished factor times the pole predecessor -/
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

theorem sat_lift_iff (a : (ShortComplex.mk j q z).ShortExact) (L : InvertibleSheaf X)
    (s : Γ(symPow V (m+1) ⊗ L.obj,⊤)) :
    (project q (m+1) L.obj).app ⊤ s = 0 ↔
      ∃! t, (satInsert j m L.obj).app ⊤ t = s := by
  rw [sat_lift a L s]
  let e := ((sectionsFunctor (⊤ : X.Opens)).mapIso (α_ (symPow V m) D.obj L.obj).symm).toLinearEquiv
  exact e.bijective.existsUnique_iff (p:=fun t => (satMult j m L.obj).app ⊤ t = s)

theorem saturated_weighted_kernel (a : (ShortComplex.mk j q z).ShortExact) (L : InvertibleSheaf X)
    (I : X.IdealSheafData) {u : ℕ → ℕ} (d : Monotone u)
    (s : Γ(symPow V (m+1) ⊗ L.obj,⊤)) :
    ((project q (m+1) L.obj).app ⊤ s = 0 ∧ s ∈ weighted j q I u (m+1) L.obj) ↔
      ∃! t : Γ(symPow V m ⊗ (D.obj ⊗ L.obj),⊤),
        (satInsert j m L.obj).app ⊤ t = s ∧ t ∈ weighted j q I u m (D.obj ⊗ L.obj) := by
  rw [sat_lift_iff a L]
  constructor
  · rintro ⟨⟨t,rfl,k⟩,h⟩
    exact ⟨t,⟨rfl,(sat_insert_iff j q I d t).mp h⟩,fun r hr => k r hr.1⟩
  rintro ⟨t,⟨rfl,g⟩,k⟩
  have h := (sat_insert_iff j q I d t).mpr g
  refine ⟨⟨t,rfl,fun r hr => k r ⟨hr,(sat_insert_iff j q I d r).mp ?_⟩⟩,h⟩
  rwa [hr]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
