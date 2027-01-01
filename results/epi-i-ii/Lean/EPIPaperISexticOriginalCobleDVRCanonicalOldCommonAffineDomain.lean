import EPIPaperISexticOriginalCobleDVRCanonicalNativeChartReduction

/-! An old affine underneath the actual whole-conductor chart has
domain sections whenever it contains the genuine old point. The
integral scheme used is the actual old conductor Rees chart. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open EPIOneMarkedRees HomogeneousLocalization
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev J₀ := OriginalCobleOldCoordinateCenter K
private abbrev ρ := MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev Y₀ := OriginalCobleGluedOldArm K
private abbrev o := originalCobleDVROldToFirst K v
private abbrev U (t : actualReesIndex (J K v)) := originalCobleDVRSelectedGluedAffineOpen K v t 1
private abbrev d (t : actualReesIndex (J K v)) := originalCobleDVRSelectedReesDenominator K v t 1
private abbrev hd (t : actualReesIndex (J K v)) := originalCobleDVRSelectedReesDenominator_degree K v t (1 : Plane K)
private abbrev C (s : actualReesIndex (J₀ K)) := Spec (CommRingCat.of (actualReesChart (J₀ K) s))
private abbrev a (s : actualReesIndex (J₀ K)) := originalCobleOldReesAffineToGlued K s
private abbrev j (t : actualReesIndex (J K v)) := recoveredCobleDVRNativeSelectedChart K v (d K v t) (hd K v t)

private theorem originalCobleDVRCanonicalSelected_old_chart_open (s : actualReesIndex (J₀ K)) :
    IsOpenImmersion (a K s) := by
  let b := originalCobleOldReesAffineToLeft K s
  have hB : IsOpenImmersion b := by
    change IsOpenImmersion (Proj.awayι (reesAlgebra.grade (J₀ K))
      (actualReesMonomial (J₀ K) s) (reesAlgebra.monomialDegreeOne_mem_grade s.property.1)
      Nat.zero_lt_one)
    infer_instance
  let _ : IsOpenImmersion b := hB
  let _ : IsOpenImmersion (originalCobleOldLeftEmbedding K) :=
    originalCobleOldLeftEmbedding_isOpenImmersion K
  change IsOpenImmersion (b ≫ originalCobleOldLeftEmbedding K)
  infer_instance

theorem originalCobleDVRCanonicalSelected_old_inside_actual_chart
    (s : actualReesIndex (J₀ K)) (t : actualReesIndex (J K v)) (ht : (ρ K) t.val=s.val) :
    let _ : IsOpenImmersion (a K s) := originalCobleDVRCanonicalSelected_old_chart_open K s
    o K v ⁻¹ᵁ (U K v t).val ≤ (a K s).opensRange := by
  let _ : IsOpenImmersion (a K s) := originalCobleDVRCanonicalSelected_old_chart_open K s
  let _ : IsOpenImmersion (j K v t) :=
    recoveredCobleDVRNativeSelectedChart_openImmersion K v (d K v t) (hd K v t)
  have hRange : (U K v t).val = (j K v t).opensRange :=
    (recoveredCobleDVRNativeSelectedChart_top_image K v (d K v t) (hd K v t)).symm.trans
      (j K v t).image_top_eq_opensRange
  have hPB := originalCobleDVRCanonicalNativeChartReduction_cartesian K v s t ht
  have hset := Scheme.image_preimage_eq_of_isPullback hPB (Set.univ : Set (Spec (CommRingCat.of
    (Away (reesAlgebra.grade (J K v)) (d K v t)))))
  have hset' : (o K v).base ⁻¹' Set.range (j K v t).base = Set.range (a K s).base :=
    by simpa only [Set.preimage_univ,Set.image_univ] using hset.symm
  dsimp only
  intro y hy
  have hy' : y ∈ (o K v).base ⁻¹' Set.range (j K v t).base :=
    Scheme.Hom.mem_opensRange.mp ((congrArg (fun x => o K v y ∈ x) hRange).mp hy)
  have hy'' : y ∈ Set.range (a K s).base := hset' ▸ hy'
  exact Scheme.Hom.mem_opensRange.mpr hy''

theorem originalCobleDVRCanonicalOldCommonAffine_domain
    (s : actualReesIndex (J₀ K)) (t : actualReesIndex (J K v)) (ht : (ρ K) t.val=s.val)
    (V : (Y K v).affineOpens) (hV : V.val ≤ (U K v t).val) (x : Y₀ K)
    (hx : o K v x ∈ V.val) :
    IsDomain Γ(Y₀ K,(originalCobleDVRSecondAffineOldOpen K v V).val) := by
  let k := a K s
  let _ : IsOpenImmersion k := originalCobleDVRCanonicalSelected_old_chart_open K s
  let Q := (originalCobleDVRSecondAffineOldOpen K v V).val
  let P := k ⁻¹ᵁ Q
  have hQ : Q ≤ k.opensRange :=
    ((o K v).preimage_mono hV).trans
      (originalCobleDVRCanonicalSelected_old_inside_actual_chart K v s t ht)
  have hP : k ''ᵁ P = Q :=
    (k.image_preimage_eq_opensRange_inf Q).trans (inf_eq_right.mpr hQ)
  have hxQ : x ∈ Q := hx
  obtain ⟨y,hy⟩ := Scheme.Hom.mem_opensRange.mp (hQ hxQ)
  have hyP : y ∈ P := (Scheme.Hom.mem_preimage k).mpr
    ((congrArg (fun z => z∈Q) hy).mpr hxQ)
  let L := Localization.Away s.val
  let _ : IsDomain L := Localization.Away.isDomain s.property.2
  let E : actualReesChart (J₀ K) s ≃ₐ[Poly₂ K] (J₀ K).affineBlowup s.val L :=
    reesAlgebra.awayEquivAffineBlowup L s.property.1
  let _ : IsDomain (actualReesChart (J₀ K) s) :=
    Function.Injective.isDomain E.toRingHom E.injective
  let _ : IsIntegral (C K s) := inferInstanceAs
    (IsIntegral (Spec (CommRingCat.of (actualReesChart (J₀ K) s))))
  let _ : Nonempty P := ⟨⟨y,hyP⟩⟩
  let _ : IsDomain Γ(C K s,P) := inferInstance
  let e := (eqToIso (congrArg (fun V : (Y₀ K).Opens => Γ(Y₀ K,V)) hP.symm)) ≪≫ k.appIso P
  exact Function.Injective.isDomain e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).injective

end EPIPaperISexticProj.E0AlgebraicSpecialization
