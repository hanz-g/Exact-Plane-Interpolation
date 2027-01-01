import EPIPaperICobleSecondNativeExceptionalPowerChartSectionMembership

/-! Every point of the same native Rees Proj is in a nonzero
degree-one chart, not just in one of two selected charts. This uses
all actual nonzero elements of the centre and does not require
noetherianity, a chosen finite roster, or a domain hypothesis. -/
noncomputable section

namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory BiranII
open scoped AlgebraicGeometry

universe u
variable {A : Type u} [CommRing A] (I : Ideal A)

theorem nativeReesDegreeOneOpen_iSup :
    (⨆ t : actualReesIndex I,
      Proj.basicOpen (reesAlgebra.grade I) (actualReesMonomial I t)) = ⊤ := by
  let s : actualReesIndex I → A := Subtype.val
  have hI : Ideal.span (Set.range s) = I := by
    refine le_antisymm (Ideal.span_le.mpr ?_) ?_
    · rintro a ⟨t,rfl⟩
      exact t.property.1
    · intro a ha
      by_cases ha₀ : a = 0
      · exact ha₀.symm ▸ (Ideal.span (Set.range s)).zero_mem
      · exact Ideal.subset_span ⟨⟨a,ha,ha₀⟩,rfl⟩
  have hG : (HomogeneousIdeal.irrelevant (reesAlgebra.grade I)).toIdeal ≤
      Ideal.span (Set.range (actualReesMonomial I)) :=
    (reesAlgebra.irrelevant_eq_span_monomialDegreeOne hI).le
  exact Proj.iSup_basicOpen_eq_top (reesAlgebra.grade I) (actualReesMonomial I) hG

theorem nativeReesDegreeOneChart_opensRange (t : actualReesIndex I) :
    (ambientNativeChartArrow I t).opensRange =
      Proj.basicOpen (reesAlgebra.grade I) (actualReesMonomial I t) :=
  Proj.opensRange_awayι (reesAlgebra.grade I) (actualReesMonomial I t)
    (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) Nat.zero_lt_one

/-- The exact affine Scheme.Cover of the native Rees using those
degree-one chart arrows, suitable for transport to the glued model. -/
def nativeReesDegreeOneOpenCover : (Proj (reesAlgebra.grade I)).OpenCover :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) (actualReesIndex I)
    (fun t => Spec (CommRingCat.of (actualReesChart I t)))
    (ambientNativeChartArrow I)
    (fun x => by
      have h : x ∈ ⨆ t : actualReesIndex I,
          Proj.basicOpen (reesAlgebra.grade I) (actualReesMonomial I t) :=
        (nativeReesDegreeOneOpen_iSup I).ge (Set.mem_univ x)
      obtain ⟨t,ht⟩ := TopologicalSpace.Opens.mem_iSup.mp h
      have ht' : x ∈ (ambientNativeChartArrow I t).opensRange :=
        (nativeReesDegreeOneChart_opensRange I t).symm ▸ ht
      obtain ⟨y,hy⟩ := Scheme.Hom.mem_opensRange.mp ht'
      exact ⟨t,y,hy⟩)
    (nativeAmbientChart_isOpenImmersion I)

end EPIPaperI.CobleSecondBlowupChart
