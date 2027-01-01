import EPIPaperISexticOriginalCobleAffineConductor
import EPIPaperISexticOriginalASourcePrincipalIdeals

/-! An actual single original center element generates the conductor after extension to the
actual A normalization ring. This is the denominator to be used in the genuine Rees chart, not a
statement about Γ. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open EPIPaperI.ActualPlaneChartZero
open scoped OriginalANormalizationActions
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
theorem originalCobleConductorImage_mem_iff (b : SrcA K) :
    b ∈ (originalCobleAffineConductor K).map (actualImageFactorRing K) ↔
      ∃ a : AffineImageRing K, a ∈ originalCobleAffineConductor K ∧ actualImageFactorRing K a = b := by
  let A := AffineImageRing K
  let B := SrcA K
  let I := originalCobleAffineConductor K
  let f := actualImageFactorRing K
  let J : Ideal B :=
    { carrier := f '' (I : Set A)
      zero_mem' := ⟨0, I.zero_mem, map_zero f⟩
      add_mem' := by
        rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
        exact ⟨x+y,I.add_mem hx hy,map_add f x y⟩
      smul_mem' := by
        rintro c _ ⟨x,hx,rfl⟩
        have h := (originalCobleAffineConductor_mem_iff K x).mp hx
        obtain ⟨z,hz⟩ := h c
        have hzI : z ∈ I := (originalCobleAffineConductor_mem_iff K z).mpr fun d => by
          obtain ⟨w,hw⟩ := h (c*d)
          exact ⟨w, hw.trans ((mul_assoc (f x) c d).symm.trans
            (congrArg (fun u : B => u*d) hz.symm))⟩
        exact ⟨z,hzI,hz.trans (mul_comm _ _)⟩ }
  have hJ : I.map f = J := by
    apply le_antisymm
    · exact (Ideal.map_le_iff_le_comap).mpr (fun a ha => ⟨a,ha,rfl⟩)
    · rintro _ ⟨a,ha,rfl⟩
      exact Ideal.mem_map_of_mem f ha
  change b ∈ I.map f ↔ _
  exact Iff.of_eq (congrArg (fun D : Ideal B => b ∈ D) hJ)

theorem originalCobleAffineConductor_nonzero :
    ∃ a : AffineImageRing K, a ∈ originalCobleAffineConductor K ∧ a ≠ 0 := by
  let A := AffineImageRing K
  let B := SrcA K
  let I := originalCobleAffineConductor K
  let D := OriginalANormalizationCokernelR K
  let _ : IsDomain (Localization.Away (Polynomial.X : Polynomial K)) :=
    Localization.Away.isDomain Polynomial.X_ne_zero
  let _ : IsDomain B := Function.Injective.isDomain (AChart_gm K).toRingHom (AChart_gm K).injective
  let _ : IsDomain A := Function.Injective.isDomain (actualImageFactorRing K)
    (actualImageFactorRing_injective K)
  let g : PrimeSpectrum A := ⟨⊥,Ideal.isPrime_bot⟩
  have hg : g ∉ Set.range (imagePoint K) := by
    rintro ⟨i,hi⟩
    have he : (imagePoint K i).asIdeal = (⊥ : Ideal A) :=
      congrArg (fun x : PrimeSpectrum A => x.asIdeal) hi
    have hm : (⊥ : Ideal A).IsMaximal := he ▸ originalAMarkedPoint_isMaximal K i
    have hall (j : ActualE0PairIndex) : imagePoint K j = g := by
      apply PrimeSpectrum.ext
      exact (hm.eq_of_le (imagePoint K j).isPrime.ne_top bot_le).symm
    have hn : ((0,0) : ActualE0PairIndex) ≠ (1,0) := by decide
    exact hn (ten_distinct K ((hall (0,0)).trans (hall (1,0)).symm))
  let _ : Module.Finite A B := actualImageFactorRing_finite K
  let _ : Module.Finite A D := inferInstanceAs
    (Module.Finite A (SrcA K ⧸ originalANormalizationRangeR K))
  have hnot : ¬ I ≤ g.asIdeal := by
    intro h
    have hgD : g ∈ Module.support A D := Module.mem_support_iff_of_finite.mpr h
    exact hg ((congrArg (fun S : Set (PrimeSpectrum A) => g ∈ S)
      (originalANormalizationSupport K)).mp hgD)
  obtain ⟨a,ha,hn⟩ := not_le_iff_exists_mem_notMem.mp hnot
  exact ⟨a,ha,fun hz => hn (hz.symm ▸ g.asIdeal.zero_mem)⟩

theorem originalCobleAffineConductor_generator_in_image :
    ∃ a : AffineImageRing K, a ∈ originalCobleAffineConductor K ∧ a ≠ 0 ∧
      (originalCobleAffineConductor K).map (actualImageFactorRing K) =
        Ideal.span {actualImageFactorRing K a} := by
  let I := originalCobleAffineConductor K
  let f := actualImageFactorRing K
  let J := I.map f
  let _ : IsPrincipalIdealRing (SrcA K) := originalSrcA_isPrincipalIdealRing K
  let g := Submodule.IsPrincipal.generator J
  have hg : g ∈ J := Submodule.IsPrincipal.generator_mem J
  obtain ⟨a,ha,he⟩ := (originalCobleConductorImage_mem_iff K g).mp hg
  have hJ : J = Ideal.span {f a} := (Ideal.span_singleton_generator J).symm.trans
    (congrArg (fun y : SrcA K => Ideal.span {y}) he.symm)
  obtain ⟨c,hc,hn⟩ := originalCobleAffineConductor_nonzero K
  have hcJ : f c ∈ J := Ideal.mem_map_of_mem f hc
  have hc₀ : f c ≠ 0 := fun h => hn (actualImageFactorRing_injective K (h.trans (map_zero f).symm))
  have ha₀ : a ≠ 0 := by
    intro hz
    apply hc₀
    rw [hJ,hz,map_zero,Ideal.span_singleton_zero] at hcJ
    exact Ideal.mem_bot.mp hcJ
  exact ⟨a,ha,ha₀,hJ⟩

theorem originalCobleOldCoordinateCenter_conductor_generator :
    let F := (actualImageFactorRing K).comp (originalCobleAffinePlaneQuotient K)
    ∃ j : Poly₂ K, j ∈ OriginalCobleOldCoordinateCenter K ∧ F j ≠ 0 ∧
      (OriginalCobleOldCoordinateCenter K).map F = Ideal.span {F j} := by
  obtain ⟨a,ha,hn,hI⟩ := originalCobleAffineConductor_generator_in_image K
  let q := originalCobleAffinePlaneQuotient K
  let f := actualImageFactorRing K
  obtain ⟨j,hj⟩ := (show Function.Surjective q from Ideal.Quotient.mk_surjective) a
  have hjI : j ∈ OriginalCobleOldCoordinateCenter K := by
    rw [← originalCobleAffineConductor_comap K]
    change q j ∈ originalCobleAffineConductor K
    exact hj.symm ▸ ha
  have hF : (f.comp q) j = f a := congrArg f hj
  refine ⟨j,hjI,fun h => hn (actualImageFactorRing_injective K (hF.symm.trans (h.trans (map_zero f).symm))),?_⟩
  change (OriginalCobleOldCoordinateCenter K).map (f.comp q) = Ideal.span {(f.comp q) j}
  rw [← Ideal.map_map,originalCobleAffineConductor_eq_planeCenter_map K,hF]
  exact hI

end EPIPaperISexticProj.E0AlgebraicSpecialization
