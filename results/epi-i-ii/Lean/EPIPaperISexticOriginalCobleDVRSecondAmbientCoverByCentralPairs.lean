import EPIPaperISexticOriginalCobleDVRSecondCentralPairChartCover
import EPIPaperISexticOriginalCobleDVRSecondGlobalPowerPrincipalChart

/-! In the actual global second Rees, the complement of the coefficient
cut and the native g/τ charts attached to actual old pairs cover the
whole scheme. This is the cover used to glue the ideal intersection. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII TopologicalSpace
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev J (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev c := originalCobleDVRSecondCentralToGlobal K v

structure OriginalCobleDVRSecondCentralPairIndex where
  U : (F K v).affineOpens
  tτ : actualReesIndex (J K v U)
  tg : actualReesIndex (J K v U)
  domain : IsDomain Γ(F K v,U.val)
  tau_eq : tτ.val = originalCobleDVRSecondAffineTau K v U
  pair : J K v U = Ideal.span (insert tτ.val (Set.singleton tg.val))
  g_regular : ∀ y : Γ(F K v,U.val), tg.val * y ∈ Ideal.span (Set.singleton tτ.val) →
    y ∈ Ideal.span (Set.singleton tτ.val)
  tau_regular : ∀ y : Γ(F K v,U.val), tτ.val * y ∈ Ideal.span (Set.singleton tg.val) →
    y ∈ Ideal.span (Set.singleton tg.val)

abbrev originalCobleDVRSecondOffCoefficientFibre : (Y K v).Opens := (c K v).ker.support.compl

abbrev originalCobleDVRSecondPairGenerator (r : OriginalCobleDVRSecondCentralPairIndex K v)
    (b : Bool) : actualReesIndex (J K v r.U) := cond b r.tg r.tτ

abbrev OriginalCobleDVRSecondAmbientPairChartIndex :=
  Unit ⊕ (OriginalCobleDVRSecondCentralPairIndex K v × Bool)

def originalCobleDVRSecondAmbientPairChartObj : OriginalCobleDVRSecondAmbientPairChartIndex K v → Scheme.{u}
  | Sum.inl _ => (originalCobleDVRSecondOffCoefficientFibre K v).toScheme
  | Sum.inr (r,b) => Spec (CommRingCat.of
      (actualReesChart (J K v r.U) (originalCobleDVRSecondPairGenerator K v r b)))

def originalCobleDVRSecondAmbientPairChart (i : OriginalCobleDVRSecondAmbientPairChartIndex K v) :
    originalCobleDVRSecondAmbientPairChartObj K v i ⟶ Y K v :=
  match i with
  | Sum.inl _ => (originalCobleDVRSecondOffCoefficientFibre K v).ι
  | Sum.inr (r,b) => originalCobleDVRSecondGlobalDegreeOneArrow K v r.U
      (originalCobleDVRSecondPairGenerator K v r b)

instance originalCobleDVRSecondAmbientPairChart_isOpenImmersion
    (i : OriginalCobleDVRSecondAmbientPairChartIndex K v) :
    IsOpenImmersion (originalCobleDVRSecondAmbientPairChart K v i) := by
  cases i with
  | inl z =>
    change IsOpenImmersion (originalCobleDVRSecondOffCoefficientFibre K v).ι
    infer_instance
  | inr rb =>
    rcases rb with ⟨r,b⟩
    let t := originalCobleDVRSecondPairGenerator K v r b
    change IsOpenImmersion (originalCobleDVRSecondGlobalDegreeOneArrow K v r.U t)
    exact @IsOpenImmersion.comp _ _ _
      (ambientNativeChartArrow (J K v r.U) t) (originalCobleDVRSecondGlobalReesChart K v r.U)
      (nativeAmbientChart_isOpenImmersion (J K v r.U) t)
      (originalCobleDVRSecondGlobalReesChart_isOpenImmersion K v r.U)

theorem originalCobleDVRSecondAmbientPairChart_iSup :
    (⨆ i, (originalCobleDVRSecondAmbientPairChart K v i).opensRange) = ⊤ := by
  let f := c K v
  let _ : IsClosedImmersion f :=
    MorphismProperty.of_isPullback (originalCobleDVRSecondCentralOverOld_cartesian K v).flip
      (originalCobleDVROldToFirst_isClosedImmersion K v)
  have hS : (f.ker.support : Set (Y K v)) = Set.range f :=
    (Scheme.Hom.support_ker f).trans ((Scheme.Hom.isClosedEmbedding f).isClosed_range.closure_eq)
  apply top_unique
  intro y _
  apply Opens.mem_iSup.mpr
  by_cases hy : y ∈ f.ker.support
  · have hy' : y ∈ Set.range f := Set.ext_iff.mp hS y |>.mp hy
    obtain ⟨z,rfl⟩ := hy'
    obtain ⟨U,hD,tτ,tg,hτ,hJ,hgτ,hτg,hr⟩ := originalCobleDVRSecond_central_point_has_native_pair_chart K v z
    let r : OriginalCobleDVRSecondCentralPairIndex K v := ⟨U,tτ,tg,hD,hτ,hJ,hgτ,hτg⟩
    obtain h | h := hr
    · refine ⟨Sum.inr (r,false),?_⟩
      exact Scheme.Hom.mem_opensRange.mpr h
    · refine ⟨Sum.inr (r,true),?_⟩
      exact Scheme.Hom.mem_opensRange.mpr h
  · refine ⟨Sum.inl (),?_⟩
    have hy' : y ∈ originalCobleDVRSecondOffCoefficientFibre K v := hy
    exact Scheme.Hom.mem_opensRange.mpr ⟨⟨y,hy'⟩,rfl⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
