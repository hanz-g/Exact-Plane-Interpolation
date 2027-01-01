import EPISharedSpecMap
import EPIPaperISexticOriginalCobleDVRSecondActualEulerQuadraticSeam
import EPIPaperICobleActualMixedSquareGraphEval
import EPIPaperICobleStandardBinaryLaurentMapRanges

/-! Both mixed actual W/Γ seam cells. The seam is pulled back along
the actual full native polynomial cell map. Its domain is precisely
the genuine Laurent puncture of the appropriate original Γ chart. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CobleSecondBlowupChart TopologicalSpace LaurentPolynomial
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev e := originalCobleStrictTransformIsoSource K
private abbrev s := originalCobleDVRSecondCentralGammaToW K (v K)
private abbrev py := originalCobleDVRSecondActualEulerBaseProjection K
private abbrev pz := originalCobleDVRSecondActualEulerProjection K
private abbrev q := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev c (i : Fin 2) := originalCobleDVRSecondActualEulerPolynomialCell K i i
private abbrev x (i : Fin 2) := standardBinaryPolynomialChartArrow K i
private abbrev U (i : Fin 2) := Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) K)
  (MvPolynomial.X i : MvPolynomial (Fin 2) K)
private abbrev M {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :=
  Spec.map (CommRingCat.ofHom f)
private abbrev p : K[X] →+* LaurentPolynomial K := Polynomial.toLaurent
private abbrev r : K[X] →+* LaurentPolynomial K := standardBinaryLaurentPolynomialReverse K
private abbrev w := originalCobleDVRSecondActualEulerSeamQuadraticMap K

abbrev originalCobleDVRSecondActualEulerMixedSeamCellArrow :
    Spec (CommRingCat.of (LaurentPolynomial K)) ⟶ Spec (CommRingCat.of ((K[X])[X])) :=
  M (eulerMixedSquareGraphEval K)
abbrev originalCobleDVRSecondActualEulerMixedSeamGammaChart (i : Fin 2) :
    Spec (CommRingCat.of (LaurentPolynomial K)) ⟶ OriginalCobleActualStrictTransform K :=
  M (p K)≫x K i≫(e K).inv
private abbrev a := originalCobleDVRSecondActualEulerMixedSeamCellArrow K
private abbrev b (i : Fin 2) := x K i≫(e K).inv
private abbrev d (i : Fin 2) := originalCobleDVRSecondActualEulerMixedSeamGammaChart K i
private abbrev Y := Spec (CommRingCat.of (K[X]))
private abbrev φ := standardBinarySquarePolynomial K
private abbrev l := LaurentPolynomial.eval₂ LaurentPolynomial.C
  ((LaurentPolynomial.isUnit_T (R := K) (2 : ℤ)).unit)

private theorem seam_chart_base (i : Fin 2) : b K i≫s K≫py K=x K i :=
  (congrArg (b K i≫·) (eulerSeam_base_projection K)).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (x K i≫·) (e K).inv_hom_id).trans (Category.comp_id _)))

private theorem square_chart (i : Fin 2) :
    x K i≫w K=M (φ K)≫x K i.rev := by
  fin_cases i
  · exact originalCobleDVRSecondActualEulerSeamQuadraticMap_X K
  · exact originalCobleDVRSecondActualEulerSeamQuadraticMap_Z K

omit [CharZero K] [IsAlgClosed K] in
private theorem forward_square :
    (p K).comp (φ K)=(l K).comp (p K) := by
  let u := (LaurentPolynomial.isUnit_T (R := K) (2 : ℤ)).unit
  have hu : (u : LaurentPolynomial K)=LaurentPolynomial.T 2 :=
    (LaurentPolynomial.isUnit_T (R := K) (2 : ℤ)).unit_spec
  apply Polynomial.ringHom_ext
  · intro a
    change p K (φ K (Polynomial.C a))=l K (p K (Polynomial.C a))
    exact (congrArg (p K) (Polynomial.eval₂_C _ _)).trans
      ((Polynomial.toLaurent_C _).trans
        ((congrArg (l K) (Polynomial.toLaurent_C a)).trans (LaurentPolynomial.eval₂_C _ _ _)).symm)
  · change p K (φ K Polynomial.X)=l K (p K Polynomial.X)
    exact (congrArg (p K) (Polynomial.eval₂_X _ _)).trans
      ((Polynomial.toLaurent_X_pow 2).trans
        ((congrArg (l K) Polynomial.toLaurent_X).trans
          ((LaurentPolynomial.eval₂_T_n LaurentPolynomial.C u 1).trans
            ((pow_one (↑u : LaurentPolynomial K)).trans hu))).symm)

omit [CharZero K] [IsAlgClosed K] in
private theorem inverse_square :
    (l K).comp (r K)=
      Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-2 : ℤ)) := by
  let u := (LaurentPolynomial.isUnit_T (R := K) (2 : ℤ)).unit
  have hu : (u : LaurentPolynomial K)=LaurentPolynomial.T 2 :=
    (LaurentPolynomial.isUnit_T (R := K) (2 : ℤ)).unit_spec
  have h₁ : (LaurentPolynomial.T (2 : ℤ) : LaurentPolynomial K)*↑(u⁻¹)=1 :=
    (congrArg (fun z => z*(↑(u⁻¹) : LaurentPolynomial K)) hu).symm.trans (Units.mul_inv u)
  have h₂ : (LaurentPolynomial.T (2 : ℤ) : LaurentPolynomial K)*LaurentPolynomial.T (-2)=1 :=
    (LaurentPolynomial.T_add 2 (-2)).symm.trans (by rw [show (2 : ℤ)+(-2)=0 by decide,LaurentPolynomial.T_zero])
  have hui : (↑(u⁻¹) : LaurentPolynomial K)=LaurentPolynomial.T (-2) :=
    (LaurentPolynomial.isUnit_T (R := K) 2).mul_left_cancel (h₁.trans h₂.symm)
  apply Polynomial.ringHom_ext
  · intro a
    change l K (LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.C a)))=_
    rw [Polynomial.toLaurent_C,LaurentPolynomial.invert_C]
    exact (LaurentPolynomial.eval₂_C _ _ _).trans (Polynomial.eval₂_C _ _).symm
  · change l K (LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.X : K[X])))=_
    rw [Polynomial.toLaurent_X,LaurentPolynomial.invert_T]
    exact (LaurentPolynomial.eval₂_T_neg_n LaurentPolynomial.C u 1).trans
      ((pow_one _).trans (hui.trans (Polynomial.eval₂_X _ _).symm))

omit [CharZero K] [IsAlgClosed K] in
private theorem laurent_chart (i : Fin 2) :
    M (p K)≫x K i.rev=M (r K)≫x K i := by
  fin_cases i
  · exact standardBinaryPolynomialLaurentChart10 K
  · exact standardBinaryPolynomialLaurentChart01 K

private theorem mixed_seam_base (i : Fin 2) :
    (a K≫c K i)≫py K=M (p K)≫x K i := by
  let C₀ : K[X] →+* (K[X])[X] := Polynomial.C
  calc
    _ = a K≫(c K i≫py K) := Category.assoc _ _ _
    _ = a K≫M C₀≫x K i := congrArg (a K≫·)
      (originalCobleDVRSecondActualEulerPolynomialCell_y K i i)
    _ = M ((eulerMixedSquareGraphEval K).comp C₀)≫x K i :=
      (Category.assoc _ _ _).symm.trans (congrArg (·≫x K i) (EPI.Shared.specMap_comp C₀ _))
    _ = _ := congrArg (fun z => M z≫x K i) (eulerMixedSquareGraphEval_y K)

private theorem mixed_seam_fibre (i : Fin 2) :
    (a K≫c K i)≫pz K=M (p K)≫x K i≫w K := by
  let C₀ : K[X] →+* (K[X])[X] := Polynomial.mapRingHom (Polynomial.C : K→+*K[X])
  calc
    _ = a K≫(c K i≫pz K) := Category.assoc _ _ _
    _ = a K≫M C₀≫x K i := congrArg (a K≫·)
      (originalCobleDVRSecondActualEulerPolynomialCell_z K i i)
    _ = M ((eulerMixedSquareGraphEval K).comp C₀)≫x K i :=
      (Category.assoc _ _ _).symm.trans (congrArg (·≫x K i) (EPI.Shared.specMap_comp C₀ _))
    _ = M ((l K).comp (r K))≫x K i :=
      congrArg (fun z => M z≫x K i) ((eulerMixedSquareGraphEval_z K).trans (inverse_square K).symm)
    _ = M (l K)≫M (r K)≫x K i :=
      (congrArg (·≫x K i) (EPI.Shared.specMap_comp (r K) (l K)).symm).trans (Category.assoc _ _ _)
    _ = M (l K)≫M (p K)≫x K i.rev := congrArg (M (l K)≫·) (laurent_chart K i).symm
    _ = M ((l K).comp (p K))≫x K i.rev :=
      (Category.assoc _ _ _).symm.trans (congrArg (·≫x K i.rev) (EPI.Shared.specMap_comp (p K) (l K)))
    _ = M ((p K).comp (φ K))≫x K i.rev :=
      congrArg (fun z => M z≫x K i.rev) (forward_square K).symm
    _ = M (p K)≫M (φ K)≫x K i.rev :=
      (congrArg (·≫x K i.rev) (EPI.Shared.specMap_comp (φ K) (p K)).symm).trans (Category.assoc _ _ _)
    _ = _ := congrArg (M (p K)≫·) (square_chart K i).symm

theorem originalCobleDVRSecondActualEulerMixedSeamCell_comm (i : Fin 2) :
    d K i≫s K=a K≫c K i := by
  apply (originalCobleDVRSecondActualEulerBinaryProduct_cartesian K).hom_ext
  · have h : (d K i≫s K)≫py K=M (p K)≫b K i≫s K≫py K := by
      change ((M (p K)≫x K i≫(e K).inv)≫s K)≫py K=M (p K)≫(x K i≫(e K).inv)≫s K≫py K
      simp only [Category.assoc]
    exact h.trans ((congrArg (M (p K)≫·) (seam_chart_base K i)).trans (mixed_seam_base K i).symm)
  · have h : (d K i≫s K)≫pz K=M (p K)≫x K i≫w K := by
      change ((M (p K)≫x K i≫(e K).inv)≫s K)≫pz K=M (p K)≫x K i≫((e K).inv≫s K≫pz K)
      simp only [Category.assoc]
    exact h.trans (mixed_seam_fibre K i).symm

private theorem b_range (i : Fin 2) :
    (b K i).opensRange=(e K).hom⁻¹ᵁ U K i :=
  (Scheme.Hom.opensRange_comp (x K i) (e K).inv).trans
    ((congrArg ((e K).inv ''ᵁ ·) (standardBinaryPolynomialChartArrow_range K i)).trans
      (Scheme.Hom.inv_image (e K) (U K i)))

private theorem base_cell_contains (i : Fin 2) :
    (s K)⁻¹ᵁ (c K i).opensRange ≤ (b K i).opensRange := by
  intro z hz
  have h₀ : s K z∈(c K i).opensRange := (Scheme.Hom.mem_preimage (s K)).mp hz
  have h₁ : s K z∈((py K)⁻¹ᵁ U K i)⊓((pz K)⁻¹ᵁ U K i) :=
    (congrArg (fun V => s K z∈V) (originalCobleDVRSecondActualEulerPolynomialCell_range K i i)).mp h₀
  have h₂ : py K (s K z)=(e K).hom z :=
    (Scheme.Hom.comp_apply (s K) (py K) z).symm.trans
      (congrArg (fun f => f z) (eulerSeam_base_projection K))
  exact (b_range K i).ge ((Scheme.Hom.mem_preimage ((e K).hom)).mpr
    ((congrArg (fun t : standardBinaryProj K => t∈U K i) h₂).mp ((Scheme.Hom.mem_preimage (py K)).mp h₁.1)))

private theorem mixed_preimage_on_base (i : Fin 2) :
    (b K i≫s K)⁻¹ᵁ (c K i).opensRange=PrimeSpectrum.basicOpen (Polynomial.X : K[X]) := by
  let f := b K i≫s K
  have hY : f≫py K=x K i := (Category.assoc _ _ _).trans (seam_chart_base K i)
  have hZ : f≫pz K=M (φ K)≫x K i.rev :=
    (by
      change ((x K i≫(e K).inv)≫s K)≫pz K=x K i≫((e K).inv≫s K≫pz K)
      simp only [Category.assoc] : f≫pz K=x K i≫w K).trans (square_chart K i)
  have h₀ : f⁻¹ᵁ ((py K)⁻¹ᵁ U K i)=⊤ := by
    rw [← Scheme.Hom.comp_preimage,hY]
    exact (congrArg ((x K i)⁻¹ᵁ ·)
      (standardBinaryPolynomialChartArrow_range K i).symm).trans
      (top_unique (fun z _ => (Scheme.Hom.mem_preimage (x K i)).mpr
        (Scheme.Hom.mem_opensRange.mpr ⟨z,rfl⟩)))
  have h₁ : f⁻¹ᵁ ((pz K)⁻¹ᵁ U K i)=PrimeSpectrum.basicOpen (Polynomial.X : K[X]) := by
    rw [← Scheme.Hom.comp_preimage,hZ,Scheme.Hom.comp_preimage]
    have hRev : (x K i.rev)⁻¹ᵁ U K i=PrimeSpectrum.basicOpen (Polynomial.X : K[X]) := by
      simpa only [Fin.rev_rev] using standardBinaryPolynomialChartArrow_preimage_rev K i.rev
    rw [hRev]
    have hMap : (M (φ K))⁻¹ᵁ PrimeSpectrum.basicOpen (Polynomial.X : K[X]) =
        (PrimeSpectrum.basicOpen (φ K Polynomial.X) : (Y K).Opens) :=
      SpecMap_preimage_basicOpen (CommRingCat.ofHom (φ K)) (Polynomial.X : K[X])
    exact hMap.trans ((congrArg (fun z : K[X] => (PrimeSpectrum.basicOpen z : (Y K).Opens))
      (Polynomial.eval₂_X _ _)).trans (PrimeSpectrum.basicOpen_pow _ 2 (by decide)))
  exact (congrArg (f⁻¹ᵁ ·) (originalCobleDVRSecondActualEulerPolynomialCell_range K i i)).trans
    ((Scheme.Hom.preimage_inf f).trans ((congrArg₂ (·⊓·) h₀ h₁).trans (top_inf_eq _)))

theorem originalCobleDVRSecondActualEulerMixedSeamCell_cartesian (i : Fin 2) :
    IsPullback (a K) (d K i) (c K i) (s K) := by
  let _ : IsOpenImmersion (b K i) := IsOpenImmersion.comp (x K i) (e K).inv
  let _ : IsOpenImmersion (M (p K)) := standardBinaryPolynomial_toLaurent_open K
  let _ : IsOpenImmersion (d K i) := IsOpenImmersion.comp (M (p K)) (b K i)
  have hrange : (s K)⁻¹ᵁ (c K i).opensRange=(d K i).opensRange := by
    calc
      _ = (b K i).opensRange⊓(s K)⁻¹ᵁ (c K i).opensRange :=
        (inf_eq_right.mpr (base_cell_contains K i)).symm
      _ = (b K i) ''ᵁ ((b K i)⁻¹ᵁ ((s K)⁻¹ᵁ (c K i).opensRange)) :=
        ((b K i).image_preimage_eq_opensRange_inf _).symm
      _ = (b K i) ''ᵁ ((b K i≫s K)⁻¹ᵁ (c K i).opensRange) :=
        congrArg ((b K i) ''ᵁ ·) (Scheme.Hom.comp_preimage _ _ _).symm
      _ = (b K i) ''ᵁ PrimeSpectrum.basicOpen (Polynomial.X : K[X]) :=
        congrArg ((b K i) ''ᵁ ·) (mixed_preimage_on_base K i)
      _ = (b K i) ''ᵁ (M (p K)).opensRange :=
        congrArg ((b K i) ''ᵁ ·) (standardBinaryPolynomial_toLaurent_range K).symm
      _ = (M (p K)≫b K i).opensRange := (Scheme.Hom.opensRange_comp _ _).symm
      _ = (d K i).opensRange := rfl
  exact IsOpenImmersion.isPullback (a K) (d K i) (c K i) (s K)
    (originalCobleDVRSecondActualEulerMixedSeamCell_comm K i) hrange

end EPIPaperISexticProj.E0AlgebraicSpecialization
