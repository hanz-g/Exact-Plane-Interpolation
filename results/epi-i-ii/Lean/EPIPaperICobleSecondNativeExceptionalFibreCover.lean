import EPIPaperICobleSecondNativeExceptionalFibre

/-! Pull the actual two degree-one opens back to the same schematic
exceptional fibre. This is a cover of the chosen local affine-base
Rees fibre, not a cover of the whole first family. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
universe u
variable {A : Type u} [CommRing A] (I : Ideal A)

theorem nativeExceptionalFibreChart_openImmersion (t : actualReesIndex I) :
    IsOpenImmersion (nativeExceptionalFibreChart I t) := by
  have h : IsOpenImmersion (ambientNativeChartArrow I t) :=
    inferInstanceAs (IsOpenImmersion (Proj.awayι (reesAlgebra.grade I) (actualReesMonomial I t)
      (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) Nat.zero_lt_one))
  exact MorphismProperty.of_isPullback (nativeExceptionalFibreChart_cartesian I t).flip h

theorem nativeExceptionalFibreChart_range (t : actualReesIndex I) :
    Set.range (nativeExceptionalFibreChart I t) =
      (nativeExceptionalFibreToProj I ⁻¹ᵁ
        Proj.basicOpen (reesAlgebra.grade I) (actualReesMonomial I t) :
          Set ↥(NativeExceptionalFibre I)) := by
  let j := ambientNativeChartArrow I t
  let p := nativeExceptionalFibreToProj I
  have h : Set.range j =
      (Proj.basicOpen (reesAlgebra.grade I) (actualReesMonomial I t) :
        Set ↥(Proj (reesAlgebra.grade I))) :=
    congrArg (fun U : (Proj (reesAlgebra.grade I)).Opens => (U : Set ↥(Proj (reesAlgebra.grade I))))
      (Proj.opensRange_awayι (reesAlgebra.grade I) (actualReesMonomial I t)
        (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) Nat.zero_lt_one)
  have hp : Set.range (nativeExceptionalFibreChart I t) = p ⁻¹' Set.range j := by
    let C := Spec (CommRingCat.of (nativeExceptionalChartRing I t))
    let f : C ⟶ NativeExceptionalFibre I := nativeExceptionalFibreChart I t
    let q := Spec.map (CommRingCat.ofHom (nativeExceptionalChartQuotient I t))
    let hCart : IsPullback f q p j := nativeExceptionalFibreChart_cartesian I t
    apply Set.ext
    intro x
    change (∃ z : C, f z = x) ↔ (∃ y : Spec (CommRingCat.of (actualReesChart I t)), j y = p x)
    constructor
    · rintro ⟨z,hz⟩
      have hw : p (f z) = j (q z) := by
        calc
          _ = (f ≫ p) z := (Scheme.Hom.comp_apply f p z).symm
          _ = (q ≫ j) z := congrArg (fun k : C ⟶ Proj (reesAlgebra.grade I) => k z) hCart.w
          _ = _ := Scheme.Hom.comp_apply q j z
      exact ⟨q z,hw.symm.trans (congrArg (fun y : NativeExceptionalFibre I => p y) hz)⟩
    · rintro ⟨y,hy⟩
      obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback hCart x y hy.symm
      exact ⟨z,hz⟩
  exact hp.trans (congrArg (fun S : Set ↥(Proj (reesAlgebra.grade I)) => p ⁻¹' S) h)

theorem nativeExceptionalFibreTwoCharts_covering (t s : actualReesIndex I)
    (h : Proj.basicOpen (reesAlgebra.grade I) (actualReesMonomial I t) ⊔
      Proj.basicOpen (reesAlgebra.grade I) (actualReesMonomial I s) = ⊤) :
    Set.range (nativeExceptionalFibreChart I t) ∪ Set.range (nativeExceptionalFibreChart I s) =
      (Set.univ : Set ↥(NativeExceptionalFibre I)) := by
  let p := nativeExceptionalFibreToProj I
  let U := Proj.basicOpen (reesAlgebra.grade I) (actualReesMonomial I t)
  let V := Proj.basicOpen (reesAlgebra.grade I) (actualReesMonomial I s)
  have hU : p ⁻¹ᵁ U ⊔ p ⁻¹ᵁ V = ⊤ :=
    (p.preimage_sup (U := U) (V := V)).symm.trans
      ((congrArg (fun W : (Proj (reesAlgebra.grade I)).Opens => p ⁻¹ᵁ W) h).trans p.preimage_top)
  exact (congrArg₂ (fun S T : Set ↥(NativeExceptionalFibre I) => S ∪ T)
    (nativeExceptionalFibreChart_range I t) (nativeExceptionalFibreChart_range I s)).trans
    (congrArg (fun W : (NativeExceptionalFibre I).Opens => (W : Set ↥(NativeExceptionalFibre I))) hU)

/-- The two actual affine quotient charts as a Bool-indexed cover. -/
def nativeExceptionalFibreTwoChartCover (t s : actualReesIndex I)
    (h : Proj.basicOpen (reesAlgebra.grade I) (actualReesMonomial I t) ⊔
      Proj.basicOpen (reesAlgebra.grade I) (actualReesMonomial I s) = ⊤) :
    (NativeExceptionalFibre I).OpenCover.{0} := by
  let X : Bool → Scheme.{u} := fun b => Bool.rec
    (Spec (CommRingCat.of (nativeExceptionalChartRing I t)))
    (Spec (CommRingCat.of (nativeExceptionalChartRing I s))) b
  let f : ∀ b, X b ⟶ NativeExceptionalFibre I := by
    intro b
    cases b
    · exact nativeExceptionalFibreChart I t
    · exact nativeExceptionalFibreChart I s
  refine Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) Bool X f ?_ ?_
  · intro x
    have hx : x ∈ Set.range (nativeExceptionalFibreChart I t) ∪
        Set.range (nativeExceptionalFibreChart I s) :=
      (congrArg (fun S : Set ↥(NativeExceptionalFibre I) => x ∈ S)
        (nativeExceptionalFibreTwoCharts_covering I t s h)).mpr (Set.mem_univ x)
    rcases hx with ⟨z,hz⟩ | ⟨z,hz⟩
    · exact ⟨false,z,hz⟩
    · exact ⟨true,z,hz⟩
  · intro b
    cases b
    · exact nativeExceptionalFibreChart_openImmersion I t
    · exact nativeExceptionalFibreChart_openImmersion I s

end EPIPaperI.CobleSecondBlowupChart
