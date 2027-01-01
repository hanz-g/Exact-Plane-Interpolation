import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.Polynomial.FieldDivision

/-! The genuine formal parameter map and the actual branch into
an étale selected open are flat. The polynomial inclusion is
injective into the actual power-series domain; cancellation of
flatness after an étale map uses its open diagonal. -/
namespace BiranII.OriginalSelectedFormalBranchFlat
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "A" => (PowerSeries k)
local notation "q" => (Polynomial.eval₂RingHom (PowerSeries.C : k →+* A) PowerSeries.X)

theorem actual_polynomial_to_formal_parameter_flat : RingHom.Flat (q) := by
  have hInj : Function.Injective q := by
    intro a b hab
    apply Polynomial.coe_injective k
    exact (Polynomial.eval₂_C_X_eq_coe (φ := a)).symm.trans
      (hab.trans (Polynomial.eval₂_C_X_eq_coe (φ := b)))
  let _ : Algebra (Polynomial k) A := (q).toAlgebra
  let _ : Module.IsTorsionFree (Polynomial k) A := Module.isTorsionFree_iff_smul_eq_zero.mpr
    (by
      intro a b h
      change q a * b = 0 at h
      rcases mul_eq_zero.mp h with ha | hb
      · exact Or.inl (hInj (ha.trans (map_zero q).symm))
      · exact Or.inr hb)
  exact inferInstanceAs (Module.Flat (Polynomial k) A)

theorem actual_selected_formal_branch_flat
    {E : Scheme.{u}} (f : E ⟶ Spec (CommRingCat.of (Polynomial k))) [Etale f]
    (l : Spec (CommRingCat.of A) ⟶ E)
    (h : l ≫ f = Spec.map (CommRingCat.ofHom q)) : Flat l := by
  let hPost : MorphismProperty.HasOfPostcompProperty @Flat @Etale :=
    MorphismProperty.hasOfPostcompProperty_iff_le_diagonal.mpr (by
      intro X Y g hg
      let _ : Etale g := hg
      change Flat (pullback.diagonal g)
      infer_instance)
  have hQ : Flat (Spec.map (CommRingCat.ofHom q)) :=
    (Flat.SpecMap_iff).mpr (actual_polynomial_to_formal_parameter_flat k)
  exact hPost.of_postcomp l f inferInstance (h.symm ▸ hQ)
end
end BiranII.OriginalSelectedFormalBranchFlat
