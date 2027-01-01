import EPIPaperISexticOriginalCobleDVRSecondWBinaryHorizontalModules

/-! Separate the literal original normalized binary arrow from its native module section computation. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev g := originalCobleDVRSecondGlobalWToGamma K v
private abbrev E := originalCobleStrictTransformIsoSource K
private abbrev a := originalCobleActualStrictTransformInclusion K
private abbrev f := (E K).inv ≫ a K
private abbrev p := originalCobleDVRSecondWToBinaryGamma K v

theorem original_Coble_actual_W_binary_to_old_arrow : p K v ≫ f K = g K v ≫ a K := by
  let e := E K
  change (g K v ≫ e.hom) ≫ (e.inv ≫ a K) = _
  rw [Category.assoc, ← Category.assoc e.hom e.inv, e.hom_inv_id, Category.id_comp]

end EPIPaperISexticProj.E0AlgebraicSpecialization
