import EPIPaperISexticOriginalAbsoluteStandardOpens

/-! Axis rigidity on the original named quotient charts, from their actual
surjective write map and the two degree-one fractions. No regularity. -/
noncomputable section
open HomogeneousLocalization AlgebraicGeometry CategoryTheory
namespace EPIPaperISexticProj
open EPIPaperISexticChartNorm
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

def originalQAxisWrite (i : Fin 3) : SexticPlanePoly K →+* LiteralSexticNamedTargetChart K i :=
  (literalSexticGradedChartQuotient K i).comp (normMap K i).toRingHom

theorem originalQAxisWrite_surjective (i : Fin 3) : Function.Surjective (originalQAxisWrite K i) :=
  (literalSexticGradedChartQuotient_surjective K i).comp (normMap_surjective K i)

theorem originalQAxisWrite_X (i j : Fin 3) :
    originalQAxisWrite K i (MvPolynomial.X j) = literalQPairLocalizationElem K i j := by
  have hn : normMap K i (MvPolynomial.X j) =
      EPIPaperISexticChartNorm.awayXRatio (R := K) i j := MvPolynomial.aeval_X _ _
  have hr : EPIPaperISexticChartNorm.awayXRatio (R := K) i j = literalTargetRatio K i j := rfl
  change literalSexticGradedChartQuotient K i (normMap K i (MvPolynomial.X j)) = _
  exact (congrArg (literalSexticGradedChartQuotient K i) (hn.trans hr)).trans
    (literalQPairLocalizationElem_ratio K i j)

theorem originalQAxisWrite_den (i : Fin 3) :
    originalQAxisWrite K i (MvPolynomial.X i) = 1 := by
  change literalSexticGradedChartQuotient K i
    (normMap K i (MvPolynomial.X i)) = _
  have hn : normMap K i (MvPolynomial.X i) =
      EPIPaperISexticChartNorm.awayXRatio (R := K) i i := MvPolynomial.aeval_X _ _
  have h1 : normMap K i (MvPolynomial.X i) = (1 : PlaneChart K i) :=
    hn.trans (EPIPaperISexticChartNorm.awayXRatio_self (R := K) i)
  exact (congrArg (fun z : PlaneChart K i => literalSexticGradedChartQuotient K i z) h1).trans
    (map_one (literalSexticGradedChartQuotient K i))

def originalQAxisUnitEval (i : Fin 3) : SexticPlanePoly K →+* K :=
  MvPolynomial.eval₂Hom (RingHom.id K) (fun j : Fin 3 => if j = i then 1 else 0)

theorem originalQAxisUnitEval_X (i j : Fin 3) :
    originalQAxisUnitEval K i (MvPolynomial.X j) = (if j = i then 1 else 0) :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-- A chart prime containing the two true transverse coordinates, pulled
back to the homogeneous polynomial generators of the chart, is the kernel
of literal evaluation at that coordinate origin. -/
theorem originalQAxis_chartPrime_comap (i : Fin 3)
    (p : PrimeSpectrum (LiteralSexticNamedTargetChart K i))
    (hp : ∀ j : Fin 3, j ≠ i → originalQAxisWrite K i (MvPolynomial.X j) ∈ p.asIdeal) :
    p.asIdeal.comap (originalQAxisWrite K i) = (originalQAxisUnitEval K i).ker := by
  let _ : p.asIdeal.IsPrime := p.isPrime
  let w := originalQAxisWrite K i
  let π := Ideal.Quotient.mk p.asIdeal
  let f := π.comp w
  let c := f.comp MvPolynomial.C
  let θ := originalQAxisUnitEval K i
  have he : c.comp θ = f := by
    apply MvPolynomial.ringHom_ext
    · intro a
      have ha : θ (MvPolynomial.C a) = a := MvPolynomial.eval₂Hom_C _ _ _
      exact congrArg c ha
    · intro j
      change c (θ (MvPolynomial.X j)) = π (w (MvPolynomial.X j))
      rw [show θ (MvPolynomial.X j) = (if j = i then (1 : K) else 0)
        from originalQAxisUnitEval_X K i j]
      by_cases h : j = i
      · subst j
        have h₁ : (if i = i then (1 : K) else 0) = 1 := ite_eq_left rfl
        rw [h₁, map_one]
        exact ((congrArg π (originalQAxisWrite_den K i)).trans (map_one π)).symm
      · rw [ite_eq_right h, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr (hp j h)).symm
  apply Ideal.ext
  intro a
  rw [Ideal.mem_comap, RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
  change f a = 0 ↔ θ a = 0
  have hh : c (θ a) = f a := RingHom.congr_fun he a
  rw [← hh]
  exact ⟨fun hz => c.injective (hz.trans (map_zero c).symm),
    fun hz => (congrArg c hz).trans (map_zero c)⟩

theorem originalQAxis_chartPrime_unique (i : Fin 3)
    (p p' : PrimeSpectrum (LiteralSexticNamedTargetChart K i))
    (hp : ∀ j : Fin 3, j ≠ i → originalQAxisWrite K i (MvPolynomial.X j) ∈ p.asIdeal)
    (hp' : ∀ j : Fin 3, j ≠ i → originalQAxisWrite K i (MvPolynomial.X j) ∈ p'.asIdeal) :
    p = p' :=
  PrimeSpectrum.ext (Ideal.comap_injective_of_surjective
    (originalQAxisWrite K i) (originalQAxisWrite_surjective K i)
      ((originalQAxis_chartPrime_comap K i p hp).trans
        (originalQAxis_chartPrime_comap K i p' hp').symm))

def originalQAxisChartInclusion (i : Fin 3) :
    Spec (CommRingCat.of (LiteralSexticNamedTargetChart K i)) ⟶ LiteralSexticQuotientProj K :=
  Proj.awayι (literalSexticQuotientPiece K) (literalQDen K i)
    (literalQDen_grade K i) Nat.zero_lt_one

instance originalQAxisChartInclusion_isOpenImmersion (i : Fin 3) :
    IsOpenImmersion (originalQAxisChartInclusion K i) := by
  unfold originalQAxisChartInclusion
  infer_instance

theorem originalQAxisChartInclusion_opensRange (i : Fin 3) :
    (originalQAxisChartInclusion K i).opensRange = literalOriginalAbsStdOpen K i := by
  unfold originalQAxisChartInclusion
  rw [Proj.opensRange_awayι]

theorem originalQAxisChartInclusion_ratio_mem_iff (i j : Fin 3)
    (p : PrimeSpectrum (LiteralSexticNamedTargetChart K i)) :
    originalQAxisChartInclusion K i p ∉ literalOriginalAbsStdOpen K j ↔
      originalQAxisWrite K i (MvPolynomial.X j) ∈ p.asIdeal := by
  let V := literalOriginalAbsStdOpen K j
  let a := originalQAxisChartInclusion K i
  let r := originalQAxisWrite K i (MvPolynomial.X j)
  have hpre : a ⁻¹ᵁ V = (PrimeSpectrum.basicOpen r :
      (Spec (CommRingCat.of (LiteralSexticNamedTargetChart K i))).Opens) := by
    rw [show r = literalQPairLocalizationElem K i j from originalQAxisWrite_X K i j]
    exact Proj.awayι_preimage_basicOpen (literalSexticQuotientPiece K)
      (literalQDen_grade K i) Nat.zero_lt_one (literalQDen_grade K j) Nat.zero_lt_one
  have hr : (p : Spec (CommRingCat.of (LiteralSexticNamedTargetChart K i))) ∈ a ⁻¹ᵁ V ↔
      r ∉ p.asIdeal :=
    (Iff.of_eq (congrArg (fun U : (Spec (CommRingCat.of (LiteralSexticNamedTargetChart K i))).Opens =>
      (p : Spec (CommRingCat.of (LiteralSexticNamedTargetChart K i))) ∈ U) hpre)).trans
        (PrimeSpectrum.mem_basicOpen r p)
  exact hr.not.trans not_not

/-- At most one true homogeneous point has precisely this coordinate
inverted. The proof works for all points of Proj, not only K-valued points. -/
theorem originalQAxisPoint_unique (i : Fin 3) (x y : LiteralSexticQuotientProj K)
    (hx : x ∈ literalOriginalAbsStdOpen K i) (hy : y ∈ literalOriginalAbsStdOpen K i)
    (hx' : ∀ j : Fin 3, j ≠ i → x ∉ literalOriginalAbsStdOpen K j)
    (hy' : ∀ j : Fin 3, j ≠ i → y ∉ literalOriginalAbsStdOpen K j) : x = y := by
  have hxr : x ∈ (originalQAxisChartInclusion K i).opensRange :=
    (originalQAxisChartInclusion_opensRange K i).symm ▸ hx
  have hyr : y ∈ (originalQAxisChartInclusion K i).opensRange :=
    (originalQAxisChartInclusion_opensRange K i).symm ▸ hy
  obtain ⟨p, hp⟩ := hxr
  obtain ⟨p', hp'⟩ := hyr
  have ha (j : Fin 3) (hj : j ≠ i) :
      originalQAxisWrite K i (MvPolynomial.X j) ∈ p.asIdeal := by
    apply (originalQAxisChartInclusion_ratio_mem_iff K i j p).mp
    rw [hp]
    exact hx' j hj
  have ha' (j : Fin 3) (hj : j ≠ i) :
      originalQAxisWrite K i (MvPolynomial.X j) ∈ p'.asIdeal := by
    apply (originalQAxisChartInclusion_ratio_mem_iff K i j p').mp
    rw [hp']
    exact hy' j hj
  exact hp.symm.trans ((congrArg (originalQAxisChartInclusion K i)
    (originalQAxis_chartPrime_unique K i p p' ha ha')).trans hp')

end EPIPaperISexticProj
