import EPIPaperISexticOriginalCobleDVRSecondGlobalAmbientOpenPowerTransition

/-! All these containments concern the literal principal charts and
the literal degree-two overlap of the original second Rees. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev V (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K v U t).val
private abbrev H (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K v U t s
private abbrev j := originalCobleDVRSecondGlobalReesChart K v
private abbrev p := originalCobleDVRSecondGlobalProjection K v
attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion

theorem original_Coble_second_principal_chart_over_actual_first_affine
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :
    V K v U t ≤ (p K v) ⁻¹ᵁ U.val := by
  let a := originalCobleDVRSecondNativeAffineReesToOpen K v U
  have h := (originalCobleDVRSecondGlobalReesChart_cartesian K v U).w
  intro x hx
  rcases hx with ⟨y,_,rfl⟩
  change p K v (j K v U y) ∈ U.val
  have he : p K v (j K v U y) = U.val.ι (a y) :=
    (Scheme.Hom.comp_apply (j K v U) (p K v) y).symm.trans
      ((congrArg (fun z => z y) h.symm).trans (Scheme.Hom.comp_apply a U.val.ι y))
  exact he.symm ▸ (a y).property

theorem original_Coble_second_native_overlap_le_left_principal
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :
    H K v U t s ≤ V K v U t := by
  let J := I K v U
  let a := ambientNativeChartArrow J t
  let l := Spec.map (CommRingCat.ofHom (reesOverlapLeftRing J t s))
  let b := j K v U
  have h : (l ≫ a) ≫ b = originalCobleDVRSecondGlobalAmbientNativeOverlap K v U t s :=
    congrArg (fun z => z ≫ b) (ambientNativeOverlap_left J t s)
  intro x hx
  obtain ⟨z,rfl⟩ := Scheme.Hom.mem_opensRange.mp hx
  have e : originalCobleDVRSecondGlobalAmbientNativeOverlap K v U t s z = b (a (l z)) :=
    (congrArg (fun f => f z) h.symm).trans
      ((Scheme.Hom.comp_apply (l ≫ a) b z).trans
        (congrArg b (Scheme.Hom.comp_apply l a z)))
  exact ⟨a (l z),⟨l z,Set.mem_univ _,rfl⟩,e.symm⟩

theorem original_Coble_second_native_overlap_le_right_principal
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :
    H K v U t s ≤ V K v U s := by
  let J := I K v U
  let a := ambientNativeChartArrow J s
  let l := Spec.map (CommRingCat.ofHom (cobleSecondNativeOverlapRight J t s))
  let b := j K v U
  have h : (l ≫ a) ≫ b = originalCobleDVRSecondGlobalAmbientNativeOverlap K v U t s :=
    congrArg (fun z => z ≫ b) (ambientNativeOverlap_right J t s)
  intro x hx
  obtain ⟨z,rfl⟩ := Scheme.Hom.mem_opensRange.mp hx
  have e : originalCobleDVRSecondGlobalAmbientNativeOverlap K v U t s z = b (a (l z)) :=
    (congrArg (fun f => f z) h.symm).trans
      ((Scheme.Hom.comp_apply (l ≫ a) b z).trans
        (congrArg b (Scheme.Hom.comp_apply l a z)))
  exact ⟨a (l z),⟨l z,Set.mem_univ _,rfl⟩,e.symm⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
