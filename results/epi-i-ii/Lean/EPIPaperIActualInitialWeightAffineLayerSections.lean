import EPIPaperIActualInitialWeightIdealRemainderShift
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence

/-! The actual affine sections of the native weighted ideal-sheaf
cokernel are the original local ideal quotient. Both maps on the
numerator have their literal native section readback. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open AlgebraicGeometry CategoryTheory Limits Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X : Scheme.{u}}

/-- Exact local comparison on the original native affine open, with
the actual endpoint ideals, not a chosen isomorphic geometric model. -/
theorem actual_native_weighted_affine_layer_sections_equiv
    (A B : X.IdealSheafData) (hBA : B ≤ A) (U : X.affineOpens)
    (x t : Γ(X,U.val)) (ν w : ℕ)
    (hA : A.ideal U = initialWeightIdeal x t ν w)
    (hB : B.ideal U = initialWeightIdeal x t ν (w+1)) :
    ∃ e : Γ(cokernel (B.sheafHomOfLE hBA),U.val) ≃ₗ[Γ(X,U.val)]
        (↥(initialWeightIdeal x t ν w) ⧸ initialWeightIdealLayerKernel x t ν w),
      ∀ (a : Γ(A.sheaf,U.val)) (b : initialWeightIdeal x t ν w),
        (b : Γ(X,U.val)) = A.sheafι.app U.val a →
        e ((cokernel.π (B.sheafHomOfLE hBA)).app U.val a) =
          (initialWeightIdealLayerKernel x t ν w).mkQ b := by
  let R := Γ(X,U.val)
  let W : Ideal R := initialWeightIdeal x t ν w
  let Q := initialWeightIdealLayerKernel x t ν w
  let φ : B.sheaf ⟶ A.sheaf := B.sheafHomOfLE hBA
  let P : Submodule R Γ(A.sheaf,U.val) :=
    LinearMap.range (ModuleCat.Hom.hom (R := R) (φ.val.app (op U.val)))
  have hA' : A.sections U.val = W := (A.sections_eq_ideal U).trans hA
  let E : Γ(A.sheaf,U.val) ≃ₗ[R] W :=
    (A.sheafSectionsEquiv U.val).trans (LinearEquiv.ofEq _ _
      (congrArg (fun K : Ideal R => (K : Submodule R R)) hA'))
  have hE (a : Γ(A.sheaf,U.val)) : (E a : R) = A.sheafι.app U.val a := rfl
  have hcompat (a : Γ(A.sheaf,U.val)) : a ∈ P ↔ E a ∈ Q := by
    change a ∈ Set.range ((B.sheafHomOfLE hBA).app U.val) ↔
      (E a : R) ∈ initialWeightIdeal x t ν (w+1)
    rw [B.mem_range_sheafHomOfLE_app_iff hBA U.val a,hE,B.sections_eq_ideal U,hB]
    exact Iff.rfl
  let g := P.mapQ Q E.toLinearMap (fun a ha => (hcompat a).mp ha)
  have hg (a : Γ(A.sheaf,U.val)) : g (P.mkQ a) = Q.mkQ (E a) := rfl
  have hi : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro y hy
    obtain ⟨a,rfl⟩ := P.mkQ_surjective y
    rw [hg] at hy
    exact (Submodule.Quotient.mk_eq_zero P).mpr
      ((hcompat a).mpr ((Submodule.Quotient.mk_eq_zero Q).mp hy))
  have hs : Function.Surjective g := by
    intro y
    obtain ⟨b,rfl⟩ := Q.mkQ_surjective y
    exact ⟨P.mkQ (E.symm b),(hg (E.symm b)).trans (congrArg Q.mkQ (E.apply_symm_apply b))⟩
  let C := TauCeti.AlgebraicGeometry.cokernelSectionsEquiv φ U
  let D := LinearEquiv.ofBijective g ⟨hi,hs⟩
  refine ⟨C.symm ≪≫ₗ D,?_⟩
  intro a b hab
  change D (C.symm ((cokernel.π φ).app U.val a)) = Q.mkQ b
  have hπ : C.symm ((cokernel.π φ).app U.val a) = P.mkQ a :=
    TauCeti.AlgebraicGeometry.cokernelSectionsEquiv_symm_π φ U a
  rw [hπ]
  change g (P.mkQ a) = Q.mkQ b
  exact (hg a).trans (congrArg Q.mkQ (Subtype.ext ((hE a).trans hab.symm)))

end
end EPIPaperI.ActualInitialWeightIdeals
