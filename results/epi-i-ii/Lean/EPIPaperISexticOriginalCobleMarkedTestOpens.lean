import EPIPaperISexticOriginalCoblePlaneCenters
import EPIPaperISexticOriginalPlanePunctureProducts

/-! The two explicit negative-twist test opens avoid the same ten actual
plane centers. At each center it suffices to use its own exact degree-one
factor on the true Y₀ chart, not a substituted affine point. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory HomogeneousLocalization TopologicalSpace
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev a (i : ActualE0PairIndex) : K := EPI.Roster.embed K (EPI.Roster.model.left i)
private theorem ha (i : ActualE0PairIndex) : IsUnit (a K i) :=
  EPI.Roster.model.left_unit (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i

private theorem markChartRead_factor (i : ActualE0PairIndex) (z : Tgt0 K) :
    originalCobleMarkedPlaneChartRead K i z =
      actualAChartPointAt K (a K i) (ha K i) (chartPullback K z) := by
  exact congrArg (paramAtA (RingHom.id K) (ha K i))
    (RingHom.congr_fun (literalY0AffineImageToNamedChart_factor K) z)

omit [CharZero K] [IsAlgClosed K] in
private theorem factor_grade (j : Fin 3) (b : K) :
    originalPlanePunctureFactor K j b ∈ planeGrade K 1 :=
  (MvPolynomial.isHomogeneous_X K j).sub
    (MvPolynomial.isHomogeneous_C_mul_X b (0 : Fin 3))

/-- The genuine degree-one localization element of the center's own
linear factor has zero under the actual marked field read. -/
theorem originalCobleMarkedLinearFactor_read_zero (i : ActualE0PairIndex) (j : Fin 2) :
    originalCobleMarkedPlaneChartRead K i
      (Away.isLocalizationElem (planeY_grade K 0)
        (factor_grade K j.succ (originalCobleMarkedPlaneCoordinate K i j))) = 0 := by
  let b := originalCobleMarkedPlaneCoordinate K i j
  let p := originalPlanePunctureFactor K j.succ b
  let r : SrcA K →+* K := (actualAChartPointAt K (a K i) (ha K i)).toRingHom
  have hp : p ∈ planeGrade K (1 • (1 : ℕ)) := by
    simpa only [one_smul] using factor_grade K j.succ b
  let x : Tgt0 K := Away.mk (planeGrade K) (planeY_grade K 0) 1 p hp
  have hloc : (Away.isLocalizationElem (planeY_grade K 0)
      (factor_grade K j.succ b) : Tgt0 K) = x := by
    simp only [x,p,Away.isLocalizationElem,pow_one]
  have h₀ : chartPolynomial K (planeY K 0) = 1 := by
    rw [chartPolynomial_Y]
    rfl
  have h₁ : chartPullback K x = chartPolynomial K p := by
    have e := away_ratio_mul (planeGrade K) (chartPolynomial K) (targetDenom K)
      (a := p) (planeY_grade K 0) hp
    rw [h₀, mul_one] at e
    exact e
  have hB : r (chartPolynomial K (planeY K j.succ)) = b := by
    have h := (markChartRead_factor K i (planeRatio K j.succ)).symm.trans
      (originalCobleMarkedPlaneChartRead_coordinate K i j)
    have h' : chartPullback K (planeRatio K j.succ) = chartPolynomial K (planeY K j.succ) :=
      (chartPullback_ratio K j.succ).trans (chartPolynomial_Y K j.succ).symm
    exact (congrArg r h').symm.trans h
  have hC : r (chartPolynomial K (MvPolynomial.C b)) = b :=
    (congrArg r (show chartPolynomial K (MvPolynomial.C b) = algebraMap K (SrcA K) b from
      MvPolynomial.eval₂Hom_C _ _ _)).trans ((actualAChartPointAt K (a K i) (ha K i)).commutes b)
  have hp₀ : r (chartPolynomial K p) = 0 := by
    change r (chartPolynomial K (planeY K j.succ - MvPolynomial.C b * planeY K 0)) = 0
    rw [map_sub, map_mul, map_sub, map_mul, h₀, map_one, hB, hC, mul_one, sub_self]
  have hx : originalCobleMarkedPlaneChartRead K i x = 0 :=
    (markChartRead_factor K i x).trans ((congrArg r h₁).trans hp₀)
  exact (congrArg (originalCobleMarkedPlaneChartRead K i) hloc).trans hx

theorem originalCobleMarkedLinearFactor_avoids (i : ActualE0PairIndex) (j : Fin 2) :
    originalCobleMarkedPlanePoint K i ∉ Proj.basicOpen (planeGrade K)
      (originalPlanePunctureFactor K j.succ (originalCobleMarkedPlaneCoordinate K i j)) := by
  let p := originalPlanePunctureFactor K j.succ (originalCobleMarkedPlaneCoordinate K i j)
  let m := originalCobleMarkedPlaneChartRead K i
  let e := CommRingCat.ofHom m
  let c := Spec.map e
  let i₀ := Proj.awayι (planeGrade K) (planeY K 0) (planeY_grade K 0) Nat.zero_lt_one
  let x := originalY0FieldOrigin K
  let R : Tgt0 K := Away.isLocalizationElem (planeY_grade K 0)
    (factor_grade K j.succ (originalCobleMarkedPlaneCoordinate K i j))
  let V := Proj.basicOpen (planeGrade K) p
  have hpoint : (c ≫ i₀) x = originalCobleMarkedPlanePoint K i := by
    have h := congrArg (fun f : Spec (CommRingCat.of K) ⟶ Proj (planeGrade K) => f x)
      (originalCobleMarkedPlaneChartRead_arrow K i).symm
    exact h.trans ((Scheme.Hom.comp_apply _ _ _).trans
      (congrArg (literalSexticOriginalQuotientToPlane K) (originalY0MarkedFieldPoint_read K i)))
  have hi₀ : i₀ ⁻¹ᵁ V = (PrimeSpectrum.basicOpen R : (Spec (CommRingCat.of (Tgt0 K))).Opens) :=
    Proj.awayι_preimage_basicOpen (planeGrade K) (planeY_grade K 0) Nat.zero_lt_one
      (factor_grade K j.succ (originalCobleMarkedPlaneCoordinate K i j)) Nat.zero_lt_one
  have h₀ : m R = 0 := originalCobleMarkedLinearFactor_read_zero K i j
  have hpre : (c ≫ i₀) ⁻¹ᵁ V = (⊥ : (Spec (CommRingCat.of K)).Opens) :=
    (Scheme.Hom.comp_preimage c i₀ V).trans
      ((congrArg (fun U : (Spec (CommRingCat.of (Tgt0 K))).Opens => c ⁻¹ᵁ U) hi₀).trans
      ((SpecMap_preimage_basicOpen e R).trans (by
        change (PrimeSpectrum.basicOpen (m R) : (Spec (CommRingCat.of K)).Opens) = ⊥
        rw [h₀, PrimeSpectrum.basicOpen_zero])))
  intro hp
  have hV : (c ≫ i₀) x ∈ V := hpoint.symm ▸ hp
  have hx : x ∈ (c ≫ i₀) ⁻¹ᵁ V := (Scheme.Hom.mem_preimage (c ≫ i₀)).mpr hV
  rw [hpre] at hx
  exact hx

theorem originalCobleMarkedTestOpen_le_complement (j : Fin 2) :
    Proj.basicOpen (planeGrade K)
      (originalPlanePunctureProduct K j.succ (fun i => originalCobleMarkedPlaneCoordinate K i j)) ≤
      originalCobleMarkedPlaneComplement K := by
  intro x hx
  apply (originalCobleMarkedPlaneComplement_mem K x).mpr
  intro i hi
  have hdvd : originalPlanePunctureFactor K j.succ (originalCobleMarkedPlaneCoordinate K i j) ∣
      originalPlanePunctureProduct K j.succ (fun t => originalCobleMarkedPlaneCoordinate K t j) :=
    Finset.dvd_prod_of_mem (fun t => originalPlanePunctureFactor K j.succ
      (originalCobleMarkedPlaneCoordinate K t j)) (Finset.mem_univ i)
  have hsub := Proj.basicOpen_mono (planeGrade K) _ _ hdvd
  change x = originalCobleMarkedPlanePoint K i at hi
  have hx' : originalCobleMarkedPlanePoint K i ∈
      Proj.basicOpen (planeGrade K)
        (originalPlanePunctureProduct K j.succ (fun t => originalCobleMarkedPlaneCoordinate K t j)) :=
    hi ▸ hx
  exact (originalCobleMarkedLinearFactor_avoids K i j) (hsub hx')

end EPIPaperISexticProj.E0AlgebraicSpecialization
