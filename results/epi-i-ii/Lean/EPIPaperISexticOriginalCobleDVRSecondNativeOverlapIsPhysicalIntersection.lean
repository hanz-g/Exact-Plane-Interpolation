import EPIPaperISexticOriginalCobleDVRSecondGlobalAmbientNativeRestriction
import EPIPaperISexticOriginalCobleDVRSecondGlobalAmbientOpenPowerTransition

/-! The overlap used by all actual target scalar calculations is exactly
the physical intersection of the original two native principal opens:
the native denominator is the product of their literal degree-one
monomials. This equality is maintained after actual W pullback. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev a (U : (F K v).affineOpens) := originalCobleDVRSecondGlobalReesChart K v U
private abbrev P (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K v U t).val
private abbrev H (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K v U t s
private abbrev f := originalCobleDVRSecondGlobalWToSecond K v
attribute [local instance] originalCobleDVRSecondGlobalReesChart_isOpenImmersion
attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion

theorem original_Coble_DVR_second_global_native_overlap_eq_physical_intersection
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :
    H K v U t s = P K v U t ⊓ P K v U s := by
  let J := I K v U
  let G := reesAlgebra.grade J
  let x := actualReesMonomial J t
  let y := actualReesMonomial J s
  let j := a K v U
  let D₀ := Proj.basicOpen G x
  let D₁ := Proj.basicOpen G y
  let b := ambientNativeOverlapArrow J t s
  have hb : b.opensRange = Proj.basicOpen G (x*y) :=
    Proj.opensRange_awayι G (x*y)
      (SetLike.mul_mem_graded (reesAlgebra.monomialDegreeOne_mem_grade t.property.1)
        (reesAlgebra.monomialDegreeOne_mem_grade s.property.1)) (by decide : 0 < 1 + 1)
  have h₀ : P K v U t = j ''ᵁ D₀ :=
    (original_Coble_DVR_second_global_principal_open_is_native_range K v U t).trans
      ((Scheme.Hom.opensRange_comp (ambientNativeChartArrow J t) j).trans
        (congrArg (j ''ᵁ ·) (nativeReesDegreeOneChart_opensRange J t)))
  have h₁ : P K v U s = j ''ᵁ D₁ :=
    (original_Coble_DVR_second_global_principal_open_is_native_range K v U s).trans
      ((Scheme.Hom.opensRange_comp (ambientNativeChartArrow J s) j).trans
        (congrArg (j ''ᵁ ·) (nativeReesDegreeOneChart_opensRange J s)))
  have hI : j ''ᵁ (D₀ ⊓ D₁) = (j ''ᵁ D₀) ⊓ (j ''ᵁ D₁) :=
    TopologicalSpace.Opens.ext (Set.image_inter j.injective)
  calc
    H K v U t s = j ''ᵁ b.opensRange := Scheme.Hom.opensRange_comp b j
    _ = j ''ᵁ Proj.basicOpen G (x*y) := congrArg (j ''ᵁ ·) hb
    _ = j ''ᵁ (D₀ ⊓ D₁) := congrArg (j ''ᵁ ·) (Proj.basicOpen_mul G x y)
    _ = (j ''ᵁ D₀) ⊓ (j ''ᵁ D₁) := hI
    _ = _ := congrArg₂ (· ⊓ ·) h₀.symm h₁.symm

theorem original_Coble_W_native_overlap_eq_physical_intersection
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :
    (f K v) ⁻¹ᵁ H K v U t s = ((f K v) ⁻¹ᵁ P K v U t) ⊓ ((f K v) ⁻¹ᵁ P K v U s) :=
  (congrArg (f K v ⁻¹ᵁ ·) (original_Coble_DVR_second_global_native_overlap_eq_physical_intersection K v U t s)).trans
    ((f K v).preimage_inf)

end EPIPaperISexticProj.E0AlgebraicSpecialization
