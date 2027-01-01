import EPIPaperISexticOriginalCobleOriginalCubicSquareOnOldGammaExceptionalUnion

/-! The actual old extra neighbourhood of E_i is its SAME chosen
Γ∪E_i cubic frame region intersected with the actual A-coordinate
cubic unit open. Every point of the original labelled E_i lies
there; on any smaller old open the same cubic coefficient is a unit. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev S := OriginalCobleGluedOldArm K
private abbrev π := originalCobleGluedOldProjection K
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := pullback.fst (π K) (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev Z (i : Fin 10) := originalCobleOldGammaExceptionalUnion K i
private abbrev j (i : Fin 10) := originalCobleOldGammaExceptionalUnionInclusion K i
private abbrev b (i : Fin 10) := originalCobleOldExceptionalToGammaUnion K i
private abbrev P := originalCobleCubicSquarePlaneOpen K 0
private abbrev U (i : Fin 10) (c : planeGrade K 3) := originalCobleOldCubicFrameNeighbourhood K i c
private abbrev C (c : planeGrade K 3) := (π K).app (P K) (originalCoblePlaneHomogeneousChartCoefficient K 3 c 0)

abbrev originalCobleOldEiCubicContactNeighbourhood (i : Fin 10) (c : planeGrade K 3) : (S K).Opens :=
  U K i c ⊓ (S K).basicOpen (C K c)

theorem original_coble_old_Ei_cubic_contact_neighbourhood_contains
    (i : Fin 10) (c : planeGrade K 3)
    (hc : originalCobleCubicAtNode K (originalCobleFinTenOrder i) c.val≠0)
    (a : Z K i ⟶ (U K i c).toScheme) (ha : a≫(U K i c).ι=j K i)
    (x : E K i) :
    p K i x∈originalCobleOldEiCubicContactNeighbourhood K i c := by
  have h := (original_coble_old_Gamma_and_labelled_Ei_inclusions_over_Y K i).2
  have hc₁ : p K i = b K i≫a≫(U K i c).ι :=
    h.symm.trans (congrArg (b K i≫·) ha.symm)
  have hpt : p K i x=(U K i c).ι (a (b K i x)) :=
    (congrArg (fun f => f x) hc₁).trans
      ((Scheme.Hom.comp_apply _ _ _).trans (Scheme.Hom.comp_apply _ _ _))
  have hU : p K i x∈U K i c := by
    rw [hpt]
    exact (a (b K i x)).property
  exact ⟨hU,original_coble_chosen_cubic_unit_neighbourhood_contains_whole_actual_Ei K i c hc x⟩

theorem original_coble_old_Ei_cubic_contact_neighbourhood_coeff_unit
    (i : Fin 10) (c : planeGrade K 3) (V : (S K).Opens)
    (hV : V≤originalCobleOldEiCubicContactNeighbourhood K i c)
    (hP : V≤π K ⁻¹ᵁ P K) :
    IsUnit (originalCobleOldPulledCubicCoefficient K c 0 V hP) := by
  let W := (S K).basicOpen (C K c)
  let hW : V≤W := hV.trans inf_le_right
  let h₀ : W≤π K ⁻¹ᵁ P K := (S K).basicOpen_le (C K c)
  let m : V ⟶ W := homOfLE hW
  let n : W ⟶ π K ⁻¹ᵁ P K := homOfLE h₀
  have h : (homOfLE hP : V ⟶ π K ⁻¹ᵁ P K)=m≫n := Subsingleton.elim _ _
  have h₁ : IsUnit ((S K).presheaf.map n.op (C K c)) := (S K).toRingedSpace.isUnit_res_basicOpen (C K c)
  change IsUnit ((S K).presheaf.map (homOfLE hP).op (C K c))
  rw [h,op_comp,Functor.map_comp]
  exact h₁.map ((S K).presheaf.map m.op).hom

end EPIPaperISexticProj.E0AlgebraicSpecialization
