import EPIThinProjTwistLocalFrame
import EPIActualPullbackOpenFrame
import EPIPaperISexticOriginalPlaneStandardCover
import EPIPaperISexticOriginalCobleOldArmComplement

/-! The actual original pulled plane twist, locally framed on each
true inverse-image standard chart of the exact old Coble projection. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev π := originalCobleGluedOldProjection K
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev U (i : Fin 3) := Proj.basicOpen (planeGrade K) (planeY K i)
private abbrev V (i : Fin 3) := (π K) ⁻¹ᵁ U K i
private abbrev L (n : ℤ) : (Y K).Modules :=
  (pullback (π K)).obj (Proj.twistingSheaf (planeGrade K) n)

/-- The very same pulled plane twist over each actual chart preimage
is isomorphic to the structure sheaf of that open subscheme. -/
def originalCobleOld_pulled_plane_twist_chart_iso (n : ℤ) (i : Fin 3) :
    (show (V K i).toScheme.Modules from SheafOfModules.unit (V K i).toScheme.ringCatSheaf) ≅
      (L K n).restrict (V K i).ι :=
  EPI.ActualPullbackOpenFrame.pullbackOpenFrame (π K) (U K i) (Proj.twistingSheaf (planeGrade K) n)
    (Proj.twistingSheaf.epiThinChartIso (𝒜 := planeGrade K) n (planeY K i) (planeY_grade K i))

/-- These actual three chart preimages supply the genuine frame near
every point of the old surface, including points over the marked centre. -/
theorem originalCobleOld_pulled_plane_twist_locally_trivial (n : ℤ) (x : Y K) :
    ∃ i : Fin 3, x ∈ V K i ∧
      Nonempty ((show (V K i).toScheme.Modules from
        SheafOfModules.unit (V K i).toScheme.ringCatSheaf) ≅ (L K n).restrict (V K i).ι) := by
  have hx : π K x ∈ ⨆ i : Fin 3, U K i :=
    (literalSexticOriginalPlane_standardCover K).ge (Opens.mem_top (π K x))
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
  exact ⟨i,(Scheme.Hom.mem_preimage (π K)).mpr hi,
    ⟨originalCobleOld_pulled_plane_twist_chart_iso K n i⟩⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
