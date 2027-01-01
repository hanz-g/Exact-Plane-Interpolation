import EPIPaperISexticOriginalCobleDVRSecondGlobalCentralNativeChart
import EPIPaperISexticOriginalCobleDVRSecondEveryOldNativePair
import EPIPaperISexticOriginalCobleDVRSecondSelectedWCover
import EPIPaperICobleSecondNativeAllDegreeOneCover

/-! Each actual central point lies in one of the two native charts of the
same ordered regular pair at its original old base point. The witness
of the first affine chart and the ring are not selected afterwards. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII TopologicalSpace
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev J (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev c := originalCobleDVRSecondCentralToGlobal K v
private abbrev a := originalCobleDVRSecondGlobalDegreeOneArrow K v

theorem originalCobleDVRSecond_central_point_has_native_pair_chart
    (z : OriginalCobleDVRSecondCentralFibre K v) :
    ∃ U : (F K v).affineOpens,
      let A := Γ(F K v,U.val)
      let I := J K v U
      IsDomain A ∧
      ∃ tτ tg : actualReesIndex I,
        tτ.val = originalCobleDVRSecondAffineTau K v U ∧
        I = Ideal.span (insert tτ.val (Set.singleton tg.val)) ∧
        (∀ y : A, tg.val * y ∈ Ideal.span (Set.singleton tτ.val) →
          y ∈ Ideal.span (Set.singleton tτ.val)) ∧
        (∀ y : A, tτ.val * y ∈ Ideal.span (Set.singleton tg.val) →
          y ∈ Ideal.span (Set.singleton tg.val)) ∧
        c K v z ∈ Set.range (a K v U tτ) ∪ Set.range (a K v U tg) := by
  let x := originalCobleDVRSecondCentralToOld K v z
  obtain ⟨U,hU,hD,tτ,tg,hτ,hJ,hgτ,hτg⟩ := originalCobleDVRSecondCenter_nativePair_every_old_point K v x
  refine ⟨U,hD,tτ,tg,hτ,hJ,hgτ,hτg,?_⟩
  let p := originalCobleDVRSecondGlobalProjection K v
  let j := originalCobleDVROldToFirst K v
  let F₀ := U.val.ι
  let o : U.val.toScheme := ⟨j x,hU⟩
  have hZ : p (c K v z) = F₀ o := by
    have h := congrArg (fun f : OriginalCobleDVRSecondCentralFibre K v ⟶ F K v => f z)
      (originalCobleDVRSecondCentralOverOld_cartesian K v).w
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans (h.trans (Scheme.Hom.comp_apply _ _ _))
  obtain ⟨w,hw,_⟩ := Scheme.exists_preimage_of_isPullback
    (originalCobleDVRSecondGlobalReesChart_cartesian K v U).flip (c K v z) o hZ
  let I := J K v U
  let H (t : actualReesIndex I) := Proj.basicOpen (reesAlgebra.grade I) (actualReesMonomial I t)
  have hTop : H tτ ⊔ H tg = ⊤ :=
    actualRees_pair_opens_cover I tτ.val tg.val hJ.symm tτ.property.1 tg.property.1
  have hwTop : w ∈ H tτ ⊔ H tg := hTop.ge (Set.mem_univ w)
  obtain hn | hn := Opens.mem_sup.mp hwTop
  · apply Set.mem_union_left
    have hn' : w ∈ (ambientNativeChartArrow I tτ).opensRange :=
      (nativeReesDegreeOneChart_opensRange I tτ).symm ▸ hn
    obtain ⟨y,hy⟩ := Scheme.Hom.mem_opensRange.mp hn'
    refine ⟨y,?_⟩
    change (ambientNativeChartArrow I tτ ≫ originalCobleDVRSecondGlobalReesChart K v U) y = c K v z
    exact (Scheme.Hom.comp_apply _ _ _).trans
      ((congrArg (fun x => originalCobleDVRSecondGlobalReesChart K v U x) hy).trans hw)
  · apply Set.mem_union_right
    have hn' : w ∈ (ambientNativeChartArrow I tg).opensRange :=
      (nativeReesDegreeOneChart_opensRange I tg).symm ▸ hn
    obtain ⟨y,hy⟩ := Scheme.Hom.mem_opensRange.mp hn'
    refine ⟨y,?_⟩
    change (ambientNativeChartArrow I tg ≫ originalCobleDVRSecondGlobalReesChart K v U) y = c K v z
    exact (Scheme.Hom.comp_apply _ _ _).trans
      ((congrArg (fun x => originalCobleDVRSecondGlobalReesChart K v U x) hy).trans hw)

end EPIPaperISexticProj.E0AlgebraicSpecialization
