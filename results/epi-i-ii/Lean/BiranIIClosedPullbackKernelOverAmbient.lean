import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

namespace BiranII.ClosedPullbackKernelOverAmbient
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

/-- The same marked closed ideal read from its fibre or from the ambient
family. This is a mono pullback, not a flat base-change argument. -/
theorem closed_pullback_kernel_over_ambient {Z P F X : Scheme.{u}}
    (a : Z ⟶ F) (i : P ⟶ F) (m : F ⟶ X) [IsClosedImmersion i] [IsClosedImmersion m] :
    (pullback.fst a i).ker = (i ≫ m).ker.comap (a ≫ m) := by
  have H₀ : IsPullback (𝟙 P) i (i ≫ m) m :=
    IsPullback.of_horiz_isIso_mono ⟨Category.id_comp (i ≫ m)⟩
  have H : IsPullback i (𝟙 P) m (i ≫ m) := H₀.flip
  have h : (i ≫ m).ker.comap m = i.ker := by
    have h₁ : (H.isoPullback.hom ≫ pullback.fst m (i ≫ m)).ker = i.ker :=
      congrArg (fun e : P ⟶ F => e.ker) H.isoPullback_hom_fst
    have h₂ : (H.isoPullback.hom ≫ pullback.fst m (i ≫ m)).ker = (i ≫ m).ker.comap m := by
      rw [Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
    exact h₂.symm.trans h₁
  rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, Scheme.IdealSheafData.comap_comp, h]

end
end BiranII.ClosedPullbackKernelOverAmbient
