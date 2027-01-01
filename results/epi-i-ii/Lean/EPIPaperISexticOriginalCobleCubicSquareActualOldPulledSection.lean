import EPIPaperISexticOriginalCobleCubicSquareActualPlaneSection
import EPIPaperISexticOriginalCobleOldLeftPunctureGeometry
import EPIActualNativePullbackSections

/-! The same cubic-square and sextic maps both insert into the actual
π₀*O(6). Their coefficients are read in one pulled chart generator. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Scheme.Modules EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev π := originalCobleGluedOldProjection K
private abbrev T (n : ℕ) := Proj.twistingSheaf (planeGrade K) (n : ℤ)

abbrev originalCobleOldHomogeneousPulledTwist (n : ℕ) : (Y K).Modules := (pullback (π K)).obj (T K n)

def originalCobleOldHomogeneousPulledSection (n : ℕ) (P : planeGrade K n) :
    Γ(originalCobleOldHomogeneousPulledTwist K n,⊤) :=
  actualNativePullSectionLE (π K) (T K n) ⊤ ⊤ le_rfl
    (originalCoblePlaneHomogeneousSection K n P)

abbrev originalCobleOldCubicSquarePulledArrow (p : planeGrade K 3) :
    SheafOfModules.unit (Y K).ringCatSheaf ⟶ originalCobleOldHomogeneousPulledTwist K 6 :=
  (originalCobleOldHomogeneousPulledTwist K 6).unitHomEquivTop.symm
    (originalCobleOldHomogeneousPulledSection K 6 (originalCobleCubicSquarePlaneNumerator K p))

abbrev originalCobleOldSexticPulledArrow :
    SheafOfModules.unit (Y K).ringCatSheaf ⟶ originalCobleOldHomogeneousPulledTwist K 6 :=
  (originalCobleOldHomogeneousPulledTwist K 6).unitHomEquivTop.symm
    (originalCobleOldHomogeneousPulledSection K 6 (originalCobleSexticDegreeSixNumerator K))

abbrev originalCobleOldHomogeneousPulledChartFrameSection (n : ℕ) (i : Fin 3)
    (V : (Y K).Opens) (h : V ≤ (π K) ⁻¹ᵁ originalCobleCubicSquarePlaneOpen K i) :
    Γ(originalCobleOldHomogeneousPulledTwist K n,V) :=
  actualNativePullSectionLE (π K) (T K n) (originalCobleCubicSquarePlaneOpen K i) V h
    (originalCoblePlaneHomogeneousChartGenerator K n i)

theorem original_coble_actual_old_homogeneous_section_coefficient
    (n : ℕ) (P : planeGrade K n) (i : Fin 3) (V : (Y K).Opens)
    (h : V ≤ (π K) ⁻¹ᵁ originalCobleCubicSquarePlaneOpen K i) :
    (originalCobleOldHomogeneousPulledTwist K n).presheaf.map V.leTop.op
        (originalCobleOldHomogeneousPulledSection K n P) =
      (π K).appLE (originalCobleCubicSquarePlaneOpen K i) V h
          (originalCoblePlaneHomogeneousChartCoefficient K n P i) •
        originalCobleOldHomogeneousPulledChartFrameSection K n i V h := by
  let g := π K
  let M := T K n
  let U := originalCobleCubicSquarePlaneOpen K i
  let N := originalCobleOldHomogeneousPulledTwist K n
  let S := originalCoblePlaneHomogeneousSection K n P
  let a := originalCoblePlaneHomogeneousChartCoefficient K n P i
  let s := originalCoblePlaneHomogeneousChartGenerator K n i
  have h₁ : N.presheaf.map V.leTop.op (originalCobleOldHomogeneousPulledSection K n P) =
      actualNativePullSectionLE g M ⊤ V le_top S :=
    actualNativePullSectionLE_restrict_source g M ⊤ le_rfl V.leTop.le S
  have h₂ : actualNativePullSectionLE g M U V h (M.presheaf.map U.leTop.op S) =
      actualNativePullSectionLE g M ⊤ V le_top S :=
    actualNativePullSectionLE_restrict_target g M U.leTop.le V h S
  calc
    _ = actualNativePullSectionLE g M U V h (M.presheaf.map U.leTop.op S) := h₁.trans h₂.symm
    _ = actualNativePullSectionLE g M U V h (a • s) :=
      congrArg (actualNativePullSectionLE g M U V h) (original_coble_plane_native_homogeneous_section_frame K n P i)
    _ = (g.appLE U V h a) • actualNativePullSectionLE g M U V h s := by
      unfold actualNativePullSectionLE
      (rw [actualNativePullSection_mul,Scheme.Modules.map_smul]; rfl)
    _ = _ := rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
