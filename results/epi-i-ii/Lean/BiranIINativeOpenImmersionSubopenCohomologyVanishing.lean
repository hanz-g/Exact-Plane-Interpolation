import BiranIINativeOpenImmersionCohomologyVanishing

/-! Transfer genuine cohomology vanishing on any actual subopen
of an open chart. Only the already checked actual open-immersion
comparison and the canonical restriction-composition module iso are
used. In particular the selected localized Rees chart need not be
reselected separately for every principal coefficient. -/
namespace BiranII.NativeOpenImmersionSubopenCohomologyVanishing
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeOpenImmersionCohomologyVanishing
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_open_immersion_cohomologyOn_image_succ_zero_iff
    {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) (U : Y.Opens) (n : ℕ) :
    Subsingleton (cohomologyOn M (n+1) (j ''ᵁ U)) ↔
      Subsingleton (cohomologyOn (M.restrict j) (n+1) U) := by
  let f : U.toScheme ⟶ X := U.ι ≫ j
  let _ : IsOpenImmersion f := inferInstance
  have hR : f.opensRange = j ''ᵁ U := by
    change (U.ι ≫ j).opensRange = j ''ᵁ U
    rw [Scheme.Hom.opensRange_comp, U.opensRange_ι]
  have h₁ := actual_native_open_immersion_cohomology_succ_zero_iff f M n
  rw [hR] at h₁
  have h₂ := actual_native_open_immersion_cohomology_succ_zero_iff U.ι (M.restrict j) n
  rw [U.opensRange_ι] at h₂
  let e : M.restrict f ≅ (M.restrict j).restrict U.ι :=
    (Scheme.Modules.restrictFunctorComp U.ι j).app M
  exact h₁.trans ((Scheme.Modules.subsingleton_cohomology_congr e (n+1)).trans h₂.symm)

theorem actual_native_open_immersion_cohomologyOn_preimage_succ_zero_iff
    {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) (V : X.Opens) (hV : V ≤ j.opensRange) (n : ℕ) :
    Subsingleton (cohomologyOn M (n+1) V) ↔
      Subsingleton (cohomologyOn (M.restrict j) (n+1) (j ⁻¹ᵁ V)) := by
  have hR : j ''ᵁ (j ⁻¹ᵁ V) = V := by
    rw [j.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hV]
  have h := actual_native_open_immersion_cohomologyOn_image_succ_zero_iff
    j M (j ⁻¹ᵁ V) n
  rw [hR] at h
  exact h

end
end BiranII.NativeOpenImmersionSubopenCohomologyVanishing
