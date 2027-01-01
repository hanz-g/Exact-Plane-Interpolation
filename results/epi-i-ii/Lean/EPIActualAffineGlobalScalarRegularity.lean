import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.TorsionFree

/-! A regular global scalar on an affine scheme remains regular on
all its opens, using actual distinguished localizations and separatedness. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPI.ActualPrincipalSpecialization
universe u
variable {X : Scheme.{u}}

/-- The scalar action on sections of any open of the same affine scheme
is injective once the scalar is regular on its actual affine ring. -/
theorem isRegular_restriction_of_affine_global [IsAffine X] (r : Γ(X,⊤)) (hr : IsRegular r)
    (U : X.Opens) : IsRegular (X.presheaf.map U.leTop.op r) := by
  let c : Γ(X,U) := X.presheaf.map U.leTop.op r
  apply (Commute.isRegular_iff (fun v : Γ(X,U) => mul_comm c v)).mpr
  intro a b hab
  refine X.IsSheaf.section_ext fun x hx => ?_
  obtain ⟨_,⟨_,⟨f,rfl⟩,rfl⟩,hxD,hDU⟩ := (isBasis_basicOpen X).exists_subset_of_mem_open hx U.isOpen
  let D : X.Opens := X.basicOpen f
  let j : D ⟶ U := homOfLE hDU
  refine ⟨D,hDU,hxD,?_⟩
  let _ : Module.Flat Γ(X,⊤) Γ(X,D) := IsLocalization.flat Γ(X,D) (Submonoid.powers f)
  have hAct : IsSMulRegular Γ(X,D) r :=
    Module.Flat.isSMulRegular_of_isRegular (R := Γ(X,⊤)) (M := Γ(X,D)) hr
  have hcomp : U.leTop.op ≫ j.op = D.leTop.op := Subsingleton.elim _ _
  have hc : X.presheaf.map j.op c = algebraMap Γ(X,⊤) Γ(X,D) r := by
    have h := (ConcreteCategory.congr_hom (X.presheaf.map_comp U.leTop.op j.op) r).symm
    change X.presheaf.map j.op c = X.presheaf.map D.leTop.op r
    exact h.trans (congrArg (fun k : op (⊤ : X.Opens) ⟶ op D => X.presheaf.map k r) hcomp)
  let h := (X.presheaf.map j.op).hom
  have he : h c * h a = h c * h b :=
    (map_mul h c a).symm.trans ((congrArg h hab).trans (map_mul h c b))
  change (X.presheaf.map j.op) a = (X.presheaf.map j.op) b
  apply hAct
  change _ • h a = _ • h b
  rw [Algebra.smul_def, Algebra.smul_def]
  exact (congrArg (fun z : Γ(X,D) => z * h a) hc.symm).trans
    (he.trans (congrArg (fun z : Γ(X,D) => z * h b) hc))

end EPI.ActualPrincipalSpecialization
