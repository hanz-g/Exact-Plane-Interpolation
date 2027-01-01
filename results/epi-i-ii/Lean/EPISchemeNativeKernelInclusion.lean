import ExactPlaneInterpolationCommon.ActualOpenSectionsNativeKernel

/-! A sectionwise image/kernel test for an actual morphism of scheme
modules. The resulting isomorphism preserves the given ambient arrow. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.SchemeNativeKernelInclusion

open ExactPlaneInterpolationCommon

universe u
noncomputable section

variable {Y : Scheme.{u}} {P M Q : Y.Modules}
  (j : P ⟶ M) (q : M ⟶ Q)

private theorem comp_eq_zero_of_range
    (hRange : ∀ U : Y.Opens, LinearMap.range (j.appₗ U) = (q.appₗ U).ker) : j ≫ q = 0 := by
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext _ _
  intro s
  have hj : (j.appₗ U) s ∈ LinearMap.range (j.appₗ U) :=
    LinearMap.mem_range.mpr ⟨s, rfl⟩
  have hk : (j.appₗ U) s ∈ (q.appₗ U).ker := (hRange U) ▸ hj
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.zero_app]
  change q.app U (j.app U s) = 0
  simpa only [Scheme.Modules.Hom.appₗ_apply] using (LinearMap.mem_ker.mp hk)

private theorem kernel_lift_isIso
    (hRange : ∀ U : Y.Opens, LinearMap.range (j.appₗ U) = (q.appₗ U).ker)
    (hInj : ∀ U : Y.Opens, Function.Injective (j.app U)) :
    IsIso (kernel.lift q j (comp_eq_zero_of_range j q hRange)) := by
  let z := comp_eq_zero_of_range j q hRange
  let l := kernel.lift q j z
  have hι : l ≫ kernel.ι q = j := kernel.lift_ι q j z
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  apply (ConcreteCategory.isIso_iff_bijective (l.app U)).mpr
  let E := actualOpenSectionsOfNativeKernel q U
  have hcomp (a : Γ(P, U)) :
      (kernel.ι q).app U (l.app U a) = j.app U a :=
    congrArg (fun f : P ⟶ M => f.app U a) hι
  have hKerInj : Function.Injective ((kernel.ι q).app U) := by
    intro s t h
    apply E.injective
    apply Subtype.ext
    exact (actualOpenSectionsOfNativeKernel_val q U s).trans
      (h.trans (actualOpenSectionsOfNativeKernel_val q U t).symm)
  constructor
  · intro a b hab
    exact hInj U ((hcomp a).symm.trans
      ((congrArg (fun t : Γ(kernel q, U) => (kernel.ι q).app U t) hab).trans (hcomp b)))
  · intro t
    let x := E t
    have hx : (x : Γ(M, U)) ∈ LinearMap.range (j.appₗ U) :=
      (hRange U).symm ▸ x.property
    obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hx
    refine ⟨a, hKerInj ?_⟩
    exact (hcomp a).trans ((Scheme.Modules.Hom.appₗ_apply j U a).symm.trans
      (ha.trans (actualOpenSectionsOfNativeKernel_val q U t)))

/-- The genuine kernel lift is an isomorphism when the sectionwise range
is exactly the sectionwise kernel and the original arrow is injective on sections. -/
def actualKernelIsoOfSectionRange
    (hRange : ∀ U : Y.Opens, LinearMap.range (j.appₗ U) = (q.appₗ U).ker)
    (hInj : ∀ U : Y.Opens, Function.Injective (j.app U)) : P ≅ kernel q :=
  let _ : IsIso (kernel.lift q j (comp_eq_zero_of_range j q hRange)) :=
    kernel_lift_isIso j q hRange hInj
  asIso (kernel.lift q j (comp_eq_zero_of_range j q hRange))

/-- The isomorphism uses the given ambient arrow, not another representative. -/
theorem actualKernelIsoOfSectionRange_hom_ι
    (hRange : ∀ U : Y.Opens, LinearMap.range (j.appₗ U) = (q.appₗ U).ker)
    (hInj : ∀ U : Y.Opens, Function.Injective (j.app U)) :
    (actualKernelIsoOfSectionRange j q hRange hInj).hom ≫ kernel.ι q = j :=
  kernel.lift_ι q j (comp_eq_zero_of_range j q hRange)

end
end EPI.SchemeNativeKernelInclusion
