import EPIPaperISexticOriginalCobleDVRSecondPhysicalAxisChosen
import EPIPaperISexticOriginalCobleDVRFirstAffineNativeRestriction

/-! On the same chosen physical off-A base axis, both chosen actual
native ordered pairs are restrictions of the same literal τ and the
same original fixed sextic F_j. No conormal lifting choice enters
either equality on a smaller first affine. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev T (b : Bool) := OriginalCobleDVRSecondPhysicalAxisChosenData K v b
private abbrev j (b : Bool) : Fin 3 := if b then 1 else 2
private abbrev L (b : Bool) := Proj.basicOpen (originalCobleDVRPlaneGrading K)
  (MvPolynomial.X (j b) : MvPolynomial (Fin 3) (PowerSeries K))
private abbrev ρ {U V : (Y K v).affineOpens} (h : V≤U) := (originalCobleDVRSecondAffineRestriction K v h).hom

theorem original_Coble_DVR_same_axis_chosen_native_pair_restrictions_equal
    (b : Bool) (T₀ T₁ : T K v b) (V : (Y K v).affineOpens)
    (h₀ : V≤T₀.r.U) (h₁ : V≤T₁.r.U) :
    ρ K v h₀ T₀.r.tτ.val = ρ K v h₁ T₁.r.tτ.val ∧
    ρ K v h₀ T₀.r.tg.val = ρ K v h₁ T₁.r.tg.val := by
  have hτ₀ := (congrArg (ρ K v h₀) T₀.r.tau_eq).trans
    (originalCobleDVRSecondAffineTau_actual_restriction K v h₀)
  have hτ₁ := (congrArg (ρ K v h₁) T₁.r.tau_eq).trans
    (originalCobleDVRSecondAffineTau_actual_restriction K v h₁)
  have hg₀ := (congrArg (ρ K v h₀) T₀.hg).trans
    (originalCobleDVRFirstAffine_fixed_sextic_actual_restriction K v h₀ (j b) (L K b) le_rfl T₀.hU)
  have hg₁ := (congrArg (ρ K v h₁) T₁.hg).trans
    (originalCobleDVRFirstAffine_fixed_sextic_actual_restriction K v h₁ (j b) (L K b) le_rfl T₁.hU)
  exact ⟨hτ₀.trans hτ₁.symm,hg₀.trans hg₁.symm⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
