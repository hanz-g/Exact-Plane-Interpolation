import BiranIIOriginalMovingDirectionGlobalSelectedPivot
import TauCeti.AlgebraicGeometry.Blowup.AwayFromCenter
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Every point in an actual first blowup fibre above one of the
finite proper marks is in one of the SAME selected separator cuts.
The homogeneous denominators are the actual s times the two
coordinate generators of its marked ideal; the argument is the
native Rees irrelevant ideal, not an abstract exceptional P¹ model. -/
namespace BiranII.OriginalMovingDirectionGlobalSelectedCover
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open EPIOneMarkedRees EPI.MarkedCenter EPI.CobleReesSeparatorCut
open BiranII
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.PowerTransport
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k] {ι : Type w} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem marked_span_pair (q : k × k) :
    markedIdeal q = Ideal.span ({markedGenerator q 0,markedGenerator q 1} : Set (R k)) := by
  change Ideal.span (Set.range (markedGenerator q)) = _
  congr 1
  ext f
  constructor
  · rintro ⟨a,rfl⟩
    fin_cases a <;> simp
  · intro h
    rcases Set.mem_insert_iff.mp h with h | h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,(Set.mem_singleton_iff.mp h).symm⟩

omit [Fintype ι] in
private theorem exact_multiplicative_denominators
    (p : ι → k × k) (j : ι) (s : R k) (a : Fin 2 → actualReesIndex (center p))
    (hGen : ∀ i, (a i).val = s * markedGenerator (p j) i)
    (z : center p) (c d : R k) (h : c * markedGenerator (p j) 0 + d * markedGenerator (p j) 1 = z.val) :
    algebraMap (R k) (reesAlgebra (center p)) s * reesAlgebra.monomialDegreeOne z.property =
      algebraMap (R k) (reesAlgebra (center p)) c * actualReesMonomial (center p) (a 0) +
        algebraMap (R k) (reesAlgebra (center p)) d * actualReesMonomial (center p) (a 1) := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul,Subalgebra.coe_add,Subalgebra.coe_algebraMap,
    Polynomial.algebraMap_eq,actualReesMonomial,reesAlgebra.coe_monomialDegreeOne,
    Polynomial.C_mul_monomial,hGen]
  rw [← map_add (Polynomial.monomial (R := R k) 1),← h]
  ring

omit [Fintype ι] in
theorem actual_original_finite_rees_two_pivots_over_separator
    (p : ι → k × k) (j : ι) (s : R k)
    (a : Fin 2 → actualReesIndex (center p))
    (hGen : ∀ i, (a i).val = s * markedGenerator (p j) i)
    (x : Proj (ReesG (center p)))
    (hs : reesProjToBaseSpec (center p) x ∈ PrimeSpectrum.basicOpen s) :
    ∃ i : Fin 2, x ∈ Proj.basicOpen (ReesG (center p)) (actualReesMonomial (center p) (a i)) := by
  let I := center p
  have hPre : (reesProjToBaseSpec I) ⁻¹ᵁ PrimeSpectrum.basicOpen s =
      Proj.basicOpen (ReesG I) (algebraMap (R k) (reesAlgebra I) s) := by
    change (Proj.toSpecZero (reesAlgebra.grade I) ≫
      Spec.map (reesAlgebra.gradeZeroEquiv I).toCommRingCatIso.hom) ⁻¹ᵁ PrimeSpectrum.basicOpen s =
      Proj.basicOpen (reesAlgebra.grade I) (algebraMap (R k) (reesAlgebra I) s)
    rw [TauCeti.AlgebraicGeometry.toSpecZero_reesAlgebra_preimage_basicOpen,
      reesAlgebra.gradeZeroEquiv_apply,SetLike.GradeZero.coe_algebraMap]
  have hMem : x ∈ (reesProjToBaseSpec I) ⁻¹ᵁ PrimeSpectrum.basicOpen s := hs
  have hMem' : x ∈ Proj.basicOpen (ReesG I) (algebraMap (R k) (reesAlgebra I) s) :=
    (congrArg (fun U : (Proj (ReesG I)).Opens => x ∈ U) hPre).mp hMem
  have hs' : algebraMap (R k) (reesAlgebra I) s ∉ x.asHomogeneousIdeal := hMem'
  by_contra! h
  have hd (i : Fin 2) : actualReesMonomial I (a i) ∈ x.asHomogeneousIdeal.toIdeal := by
    have hi := h i
    change ¬ actualReesMonomial I (a i) ∉ x.asHomogeneousIdeal at hi
    exact not_not.mp hi
  let P := x.asHomogeneousIdeal.toIdeal
  have hP : P.IsPrime := x.isPrime
  have hMon (z : I) : reesAlgebra.monomialDegreeOne z.property ∈ P := by
    have hz : z.val ∈ markedIdeal (p j) := Ideal.mem_iInf.mp z.property j
    rw [marked_span_pair (p j)] at hz
    obtain ⟨c,d,hcd⟩ := Ideal.mem_span_pair.mp hz
    have hEq := exact_multiplicative_denominators p j s a hGen z c d hcd
    have hm : algebraMap (R k) (reesAlgebra I) s * reesAlgebra.monomialDegreeOne z.property ∈ P := by
      rw [hEq]
      exact P.add_mem (P.mul_mem_left _ (hd 0)) (P.mul_mem_left _ (hd 1))
    exact (hP.mem_or_mem hm).resolve_left hs'
  let q : I → R k := Subtype.val
  have hgen : Ideal.span (Set.range q) = I := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨z,rfl⟩
      exact z.property
    · intro z hz
      exact Ideal.subset_span ⟨⟨z,hz⟩,rfl⟩
  apply x.not_irrelevant_le
  change (HomogeneousIdeal.irrelevant (ReesG I)).toIdeal ≤ P
  rw [reesAlgebra.irrelevant_eq_span_monomialDegreeOne hgen]
  apply Ideal.span_le.mpr
  rintro _ ⟨z,rfl⟩
  exact hMon z

/-- This is coverage by the SAME previously chosen global selected
pivot arrows, on every affine Rees point over the actual separator. -/
theorem actual_original_global_selected_pivots_cover_affine_separator
    (p : ι → k × k) (j : ι) (s : R k)
    (a : Fin 2 → actualReesIndex (center p))
    (e : ∀ i : Fin 2, Cut (center p) (a i) s ≃+* Localization.Away (nativeCoeff (p j) i s))
    (hGen : ∀ i, (a i).val = s * markedGenerator (p j) i)
    (x : Proj (ReesG (center p)))
    (hs : reesProjToBaseSpec (center p) x ∈ PrimeSpectrum.basicOpen s) :
    ∃ i : Fin 2, originalFiniteProjectiveFirstAffineArrow p x ∈
      Set.range (originalGlobalSelectedDirectionPivot p j i s (a i) (e i)) := by
  obtain ⟨i,hx⟩ := actual_original_finite_rees_two_pivots_over_separator p j s a hGen x hs
  let I := center p
  let A := CommRingCat.of (actualReesChart I (a i))
  let φ : Spec A ⟶ Proj (ReesG I) := Proj.awayι (ReesG I) (actualReesMonomial I (a i))
    (reesAlgebra.monomialDegreeOne_mem_grade (a i).property.1) Nat.one_pos
  let ℓ := Spec.map (CommRingCat.ofHom (includeChart I (a i) s))
  let _ : IsOpenImmersion φ := by
    let U := Proj.basicOpen (ReesG I) (actualReesMonomial I (a i))
    let E : U.toScheme ≅ Spec A := Proj.basicOpenIsoSpec (ReesG I)
      (actualReesMonomial I (a i)) (reesAlgebra.monomialDegreeOne_mem_grade (a i).property.1)
      Nat.one_pos
    let hE : IsOpenImmersion E.inv := IsOpenImmersion.of_isIso E.inv
    let hU : IsOpenImmersion U.ι := inferInstance
    have hComp : IsOpenImmersion (E.inv ≫ U.ι) :=
      @IsOpenImmersion.comp _ _ _ E.inv U.ι hE hU
    have hEq : E.inv ≫ U.ι = φ := rfl
    exact (congrArg (fun f : Spec A ⟶ Proj (ReesG I) => IsOpenImmersion f) hEq).mp hComp
  let _ : IsOpenImmersion ℓ :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := A)
      (algebraMap (R k) (actualReesChart I (a i)) s)
  have hPhi : φ.opensRange = Proj.basicOpen (ReesG I) (actualReesMonomial I (a i)) :=
    Proj.opensRange_awayι _ _ _ _
  obtain ⟨z,hz⟩ := hPhi.symm ▸ hx
  have hc : φ ≫ reesProjToBaseSpec I =
      Spec.map (CommRingCat.ofHom (algebraMap (R k) (actualReesChart I (a i)))) :=
    reesActualChart_awayι_projToBaseSpec I (a i)
  have hZ : z ∈ PrimeSpectrum.basicOpen (algebraMap (R k) (actualReesChart I (a i)) s) := by
    have h : z ∈ φ ⁻¹ᵁ ((reesProjToBaseSpec I) ⁻¹ᵁ PrimeSpectrum.basicOpen s) := by
      change reesProjToBaseSpec I (φ z) ∈ PrimeSpectrum.basicOpen s
      rw [hz]
      exact hs
    let r : CommRingCat.of (R k) ⟶ A :=
      CommRingCat.ofHom (algebraMap (R k) (actualReesChart I (a i)))
    have hComp : (φ ≫ reesProjToBaseSpec I) ⁻¹ᵁ PrimeSpectrum.basicOpen s =
        φ ⁻¹ᵁ (reesProjToBaseSpec I) ⁻¹ᵁ PrimeSpectrum.basicOpen s :=
      Scheme.Hom.comp_preimage φ (reesProjToBaseSpec I) (PrimeSpectrum.basicOpen s)
    have hMap : (φ ≫ reesProjToBaseSpec I) ⁻¹ᵁ PrimeSpectrum.basicOpen s =
        (Spec.map r) ⁻¹ᵁ PrimeSpectrum.basicOpen s :=
      congrArg (fun f : Spec A ⟶ Spec (CommRingCat.of (R k)) =>
        f ⁻¹ᵁ PrimeSpectrum.basicOpen s) hc
    have hBasic : (Spec.map r) ⁻¹ᵁ PrimeSpectrum.basicOpen s =
        PrimeSpectrum.basicOpen (algebraMap (R k) (actualReesChart I (a i)) s) :=
      SpecMap_preimage_basicOpen r s
    exact (congrArg (fun U : (Spec A).Opens => z ∈ U)
      (hComp.symm.trans (hMap.trans hBasic))).mp h
  have hL : ℓ.opensRange = PrimeSpectrum.basicOpen (algebraMap (R k) (actualReesChart I (a i)) s) :=
    Scheme.Hom.opensRange_localizationAway (R := A) _
  obtain ⟨y,hy⟩ := hL.symm ▸ hZ
  let E := Scheme.Spec.mapIso (e i).toCommRingCatIso.op
  let u := E.inv y
  have hu : Spec.map (CommRingCat.ofHom (e i).toRingHom) u = y :=
    (congrArg (fun f => f y) E.inv_hom_id)
  refine ⟨i,u,?_⟩
  change originalFiniteProjectiveFirstAffineArrow p
    (φ (ℓ (Spec.map (CommRingCat.ofHom (e i).toRingHom) u))) = _
  rw [hu,hy,hz]

private theorem pointEval_exact (p : k × k) :
    (pointEval p.1 p.2).toRingHom = MvPolynomial.eval (markCoordinate p) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    exact (MvPolynomial.aeval_C _ c).trans (MvPolynomial.eval_C c).symm
  · intro i
    rw [show (pointEval p.1 p.2).toRingHom (MvPolynomial.X i) =
      (if i=0 then p.1 else p.2) from MvPolynomial.aeval_X _ i,MvPolynomial.eval_X]
    fin_cases i <;> rfl

/-- Every point of the actual original global first blowup over the
chosen proper mark is covered by its SAME two physical pivots. -/
theorem actual_original_global_selected_pivots_cover_marked_fibre
    (p : ι → k × k) (j : ι) (s : R k)
    (a : Fin 2 → actualReesIndex (center p))
    (e : ∀ i : Fin 2, Cut (center p) (a i) s ≃+* Localization.Away (nativeCoeff (p j) i s))
    (hGen : ∀ i, (a i).val = s * markedGenerator (p j) i)
    (hs : MvPolynomial.eval (markCoordinate (p j)) s ≠ 0)
    (x : (originalFiniteProjectiveCenter p).blowup)
    (hx : (originalFiniteProjectiveCenter p).blowupToBase x =
      originalPointX₀ (p j).1 (p j).2 (⊥ : PrimeSpectrum k)) :
    ∃ i : Fin 2, x ∈ Set.range (originalGlobalSelectedDirectionPivot p j i s (a i) (e i)) := by
  let I := originalFiniteProjectiveCenter p
  let U := nativeX₀AffineOpen k
  let β := I.blowupToBase
  let g := originalFiniteProjectiveFirstAffineArrow p
  let φ := parameterization k
  let _ : IsOpenImmersion φ := by
    dsimp only [φ]
    rw [parameterization_eq_inv_comp_ι]
    infer_instance
  let _ : IsOpenImmersion g := actual_original_finite_projective_first_affine_arrow_open p
  let b := I.blowupChart U.property
  let _ : IsOpenImmersion b :=
    MorphismProperty.of_isPullback (I.isPullback_blowupChart U.property)
      (inferInstance : IsOpenImmersion U.val.ι)
  have hRange : g.opensRange = β ⁻¹ᵁ U.val :=
    (Scheme.Hom.opensRange_comp_of_isIso (originalFiniteProjectiveReesProjIso p).hom b).trans
      (I.opensRange_blowupChart U.property)
  have hB : β x ∈ U.val := by
    change β x ∈ φ ''ᵁ (⊤ : (affinePlane k).Opens)
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact ⟨affineSpecAt (p j).1 (p j).2 (⊥ : PrimeSpectrum k),hx.symm⟩
  have hPre : x ∈ β ⁻¹ᵁ U.val := hB
  have hG : x ∈ g.opensRange :=
    (congrArg (fun V : I.blowup.Opens => x ∈ V) hRange.symm).mp hPre
  obtain ⟨z,hz⟩ := hG
  have hProj := congrArg (fun f => f z) (actual_original_finite_projective_first_affine_arrow_over_plane p)
  change β (g z) = φ (reesProjToBaseSpec (center p) z) at hProj
  rw [hz,hx] at hProj
  have hZ : reesProjToBaseSpec (center p) z =
      affineSpecAt (p j).1 (p j).2 (⊥ : PrimeSpectrum k) :=
    φ.isOpenEmbedding.injective hProj.symm
  have hS : reesProjToBaseSpec (center p) z ∈ PrimeSpectrum.basicOpen s := by
    rw [hZ]
    change (pointEval (p j).1 (p j).2).toRingHom s ∉ (⊥ : Ideal k)
    rw [Ideal.mem_bot,pointEval_exact (p j)]
    exact hs
  obtain ⟨i,hi⟩ := actual_original_global_selected_pivots_cover_affine_separator p j s a e hGen z hS
  exact ⟨i,hz ▸ hi⟩

end
end BiranII.OriginalMovingDirectionGlobalSelectedCover
