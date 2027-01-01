import EPIOneMarkedReesIdealSections
import EPIOneMarkedReesWeightedEqualizer

/-! Glue/read back the actual one-mark ideal sections on this affine Rees scheme,
using the already certified weighted algebra equalizer, without another algebra model. -/

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite TopologicalSpace
open scoped AlgebraicGeometry

namespace EPIOneMarkedRees.IdealSections
open EPIOneMarkedRees.Overlap EPIOneMarkedRees.Overlap.Fractions
noncomputable section
variable {K : Type*} [Field K]

theorem actual_two_chart_cover (p : K × K) : (⨆ i : Fin 2, chartOpen p i) = ⊤ := by
  have hi : (HomogeneousIdeal.irrelevant (actualGrading p)).toIdeal =
      Ideal.span (Set.range (degreeOne p)) :=
    reesAlgebra.irrelevant_eq_span_monomialDegreeOne
      (I := markedIdeal p) (s := markedGenerator p) rfl
  exact Proj.iSup_basicOpen_eq_top (actualGrading p) (degreeOne p) hi.le

private theorem in_a_chart (p : K × K) (z : ReesScheme p) : ∃ i, z ∈ chartOpen p i := by
  have hz : z ∈ (⨆ i : Fin 2, chartOpen p i) := by
    rw [actual_two_chart_cover]
    exact Set.mem_univ z
  exact TopologicalSpace.Opens.mem_iSup.mp hz

def topCoeff (p : K × K) : R K →+* Γ(ReesScheme p, ⊤) :=
  (projection p).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of (R K))).inv.hom

abbrev chartTopMap (p : K × K) (i : Fin 2) :
    Γ(ReesScheme p, ⊤) ⟶ Γ(ReesScheme p, chartOpen p i) :=
  (ReesScheme p).presheaf.map (homOfLE (show chartOpen p i ≤ ⊤ from le_top)).op

theorem chartTopCoeff (p : K × K) (i : Fin 2) (t : R K) :
    chartTopMap p i (topCoeff p t) = chartSectionsHom p i (nativeCoeff p i t) :=
  chart_coeff_readback p i t

theorem topCoeff_mem_weighted (p : K × K) (m : ℕ) (t : R K) (ht : t ∈ markedIdeal p ^ m) :
    topCoeff p t ∈ (weightedIdealSheaf p m).sections ⊤ := by
  refine (weightedIdealSheaf p m).mem_sections_of_forall_exists fun z _ => ?_
  obtain ⟨i, hi⟩ := in_a_chart p z
  refine ⟨chartOpen p i, homOfLE le_top, hi, ?_⟩
  change chartTopMap p i (topCoeff p t) ∈ (weightedIdealSheaf p m).sections (chartOpen p i)
  rw [chartTopCoeff]
  exact (chartSection_mem_weighted_iff p m i _).mpr ((nativeChart_contraction p i m t).mpr ht)

private theorem topChart_ext (p : K × K) {s t : Γ(ReesScheme p, ⊤)}
    (h : ∀ i : Fin 2, chartTopMap p i s = chartTopMap p i t) : s = t := by
  refine (ReesScheme p).IsSheaf.section_ext (U := op ⊤) fun z _ => ?_
  obtain ⟨i, hi⟩ := in_a_chart p z
  exact ⟨chartOpen p i, le_top, hi, h i⟩

private theorem overlap_degree (p : K × K) :
    productDegreeTwo p ∈ actualGrading p ((1 : ℕ) + 1) := by
  change degreeOne p 0 * degreeOne p 1 ∈ actualGrading p ((1 : ℕ) + 1)
  exact SetLike.mul_mem_graded (A := actualGrading p) (i := 1) (j := 1)
    (degreeOne_mem p 0) (degreeOne_mem p 1)

private def overlapSectionsIso (p : K × K) :
    CommRingCat.of (NativeOverlap p) ≅ Γ(ReesScheme p, overlapOpen p) :=
  Proj.basicOpenIsoAway (actualGrading p) (productDegreeTwo p) (overlap_degree p) (by decide)

private theorem overlapSections_injective (p : K × K) : Function.Injective (overlapSectionsHom p) :=
  (ConcreteCategory.bijective_of_isIso (overlapSectionsIso p).hom).1

private theorem chartSections_injective (p : K × K) (i : Fin 2) :
    Function.Injective (chartSectionsHom p i) := by
  rw [← chartSectionsIso_hom_eq]
  exact (ConcreteCategory.bijective_of_isIso (chartSectionsIso p i).hom).1

private def chartOfTop (p : K × K) (i : Fin 2) (s : Γ(ReesScheme p, ⊤)) :
    NativeChart p i :=
  (chartSectionsIso p i).inv (chartTopMap p i s)

private theorem chartOfTop_readback (p : K × K) (i : Fin 2) (s : Γ(ReesScheme p, ⊤)) :
    chartSectionsHom p i (chartOfTop p i s) = chartTopMap p i s := by
  rw [← chartSectionsIso_hom_eq]
  exact ConcreteCategory.congr_hom (chartSectionsIso p i).inv_hom_id (chartTopMap p i s)

private theorem chartOfTop_compatible (p : K × K) (s : Γ(ReesScheme p, ⊤)) :
    restrictLeft p (chartOfTop p 0 s) = restrictRight p (chartOfTop p 1 s) := by
  let Y := ReesScheme p
  have hres :
      chartTopMap p 0 ≫ Y.presheaf.map (homOfLE (overlapLELeft p)).op =
      chartTopMap p 1 ≫ Y.presheaf.map (homOfLE (overlapLERight p)).op := by
    change Y.presheaf.map (homOfLE (show chartOpen p 0 ≤ ⊤ from le_top)).op ≫ _ =
      Y.presheaf.map (homOfLE (show chartOpen p 1 ≤ ⊤ from le_top)).op ≫ _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg Y.presheaf.map (Subsingleton.elim _ _)
  apply overlapSections_injective p
  calc
    overlapSectionsHom p (restrictLeft p (chartOfTop p 0 s)) =
        Y.presheaf.map (homOfLE (overlapLELeft p)).op
          (chartSectionsHom p 0 (chartOfTop p 0 s)) :=
      ConcreteCategory.congr_hom (left_sections_restriction p) _
    _ = Y.presheaf.map (homOfLE (overlapLELeft p)).op (chartTopMap p 0 s) := by
      rw [chartOfTop_readback]
    _ = Y.presheaf.map (homOfLE (overlapLERight p)).op (chartTopMap p 1 s) :=
      ConcreteCategory.congr_hom hres s
    _ = Y.presheaf.map (homOfLE (overlapLERight p)).op
        (chartSectionsHom p 1 (chartOfTop p 1 s)) := by rw [chartOfTop_readback]
    _ = overlapSectionsHom p (restrictRight p (chartOfTop p 1 s)) :=
      (ConcreteCategory.congr_hom (right_sections_restriction p) _).symm

private theorem chartOfTop_mem_weight (p : K × K) (m : ℕ) (i : Fin 2)
    (s : Γ(ReesScheme p, ⊤)) (hs : s ∈ (weightedIdealSheaf p m).sections ⊤) :
    chartOfTop p i s ∈ (markedIdeal p ^ m).map (nativeCoeff p i) := by
  apply (chartSection_mem_weighted_iff p m i _).mp
  rw [chartOfTop_readback]
  exact (weightedIdealSheaf p m).map_mem_sections (homOfLE le_top) hs

/-- One ambient section in the actual ideal has one original base coefficient in J^m. -/
theorem actual_topIdeal_unique_base (p : K × K) (m : ℕ) (s : Γ(ReesScheme p, ⊤)) :
    s ∈ (weightedIdealSheaf p m).sections ⊤ ↔
      ∃! t : R K, t ∈ markedIdeal p ^ m ∧ topCoeff p t = s := by
  constructor
  · intro hs
    obtain ⟨t, ⟨ht, hx, hy⟩, huniq⟩ :=
      (actual_twoChart_weighted_equalizer p m (chartOfTop p 0 s) (chartOfTop p 1 s)).mp
        ⟨chartOfTop_compatible p s, chartOfTop_mem_weight p m 0 s hs,
          chartOfTop_mem_weight p m 1 s hs⟩
    refine ⟨t, ⟨ht, topChart_ext p ?_⟩, ?_⟩
    · intro i
      fin_cases i
      · rw [chartTopCoeff]
        change (chartSectionsHom p 0).hom ((nativeCoeff p 0) t) = (chartTopMap p 0).hom s
        exact (congrArg (chartSectionsHom p 0).hom hx).trans (chartOfTop_readback p 0 s)
      · rw [chartTopCoeff]
        change (chartSectionsHom p 1).hom ((nativeCoeff p 1) t) = (chartTopMap p 1).hom s
        exact (congrArg (chartSectionsHom p 1).hom hy).trans (chartOfTop_readback p 1 s)
    · intro t' ht'
      have hchart (i : Fin 2) : nativeCoeff p i t' = chartOfTop p i s := by
        apply chartSections_injective p i
        rw [← chartTopCoeff, ht'.2, chartOfTop_readback]
      exact huniq t' ⟨ht'.1, hchart 0, hchart 1⟩
  · rintro ⟨t, ⟨ht, rfl⟩, _⟩
    exact topCoeff_mem_weighted p m t ht

/-- Weighted compatible native sections glue to one actual structure section in the
ideal, with both actual open restriction readbacks. -/
theorem glue_actual_weighted_sections (p : K × K) (m : ℕ)
    (x : NativeChart p 0) (y : NativeChart p 1)
    (h : restrictLeft p x = restrictRight p y)
    (hx : x ∈ (markedIdeal p ^ m).map (nativeCoeff p 0)) :
    ∃! s : Γ(ReesScheme p, ⊤), s ∈ (weightedIdealSheaf p m).sections ⊤ ∧
      chartTopMap p 0 s = chartSectionsHom p 0 x ∧
      chartTopMap p 1 s = chartSectionsHom p 1 y := by
  obtain ⟨t, ⟨ht, htx, hty⟩, _⟩ := actual_twoChart_weighted_descend_from_left p m x y h hx
  have h0 : chartTopMap p 0 (topCoeff p t) = chartSectionsHom p 0 x := by rw [chartTopCoeff, htx]
  have h1 : chartTopMap p 1 (topCoeff p t) = chartSectionsHom p 1 y := by rw [chartTopCoeff, hty]
  refine ⟨topCoeff p t, ⟨topCoeff_mem_weighted p m t ht, h0, h1⟩,
    fun s hs => topChart_ext p ?_⟩
  intro i
  fin_cases i
  · exact hs.2.1.trans h0.symm
  · exact hs.2.2.trans h1.symm

end
end EPIOneMarkedRees.IdealSections
