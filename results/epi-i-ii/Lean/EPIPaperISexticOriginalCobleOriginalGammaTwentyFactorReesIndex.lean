import EPIPaperISexticOriginalCobleOriginalConductorTwentyBranchPolynomial

/-! The original center has an actual nonzero plane element whose
normalized pullback is the *specific* roster product P(X/Z). It indexes
a genuinely available degree-one old Rees chart, not a replacement chart. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj BiranII
open EPIPaperI.ActualPlaneChartZero (Poly₂)
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalCobleOldCenter_has_literal_twenty_factor_index :
    let F := (actualImageFactorRing K).comp (originalCobleAffinePlaneQuotient K)
    ∃ j : actualReesIndex (OriginalCobleOldCoordinateCenter K),
      F j.val = actualAChartXZPolynomial K (originalCobleEulerAllBranchPolynomial K) ∧
      F j.val ≠ 0 ∧
      (OriginalCobleOldCoordinateCenter K).map F = Ideal.span (Set.singleton (F j.val)) := by
  let I := OriginalCobleOldCoordinateCenter K
  let C := originalCobleAffineConductor K
  let f := actualImageFactorRing K
  let q := originalCobleAffinePlaneQuotient K
  let F := f.comp q
  let P := actualAChartXZPolynomial K (originalCobleEulerAllBranchPolynomial K)
  have hP : I.map F = Ideal.span (Set.singleton P) :=
    originalCobleNormalizedCenterA_eq_branch_polynomial K
  have hC : I.map F = C.map f := by
    change I.map (f.comp q) = C.map f
    rw [← Ideal.map_map]
    exact congrArg (Ideal.map f) (originalCobleAffineConductor_eq_planeCenter_map K)
  have hIn : P ∈ C.map f :=
    (congrArg (fun D : Ideal (SrcA K) => P ∈ D) (hP.symm.trans hC)).mp
      (Ideal.mem_span_singleton_self P)
  obtain ⟨a,ha,he⟩ := (originalCobleConductorImage_mem_iff K P).mp hIn
  obtain ⟨x,hx⟩ := (show Function.Surjective q from Ideal.Quotient.mk_surjective) a
  have hxI : x ∈ I := by
    have hh : q x ∈ C := (congrArg (fun z => z ∈ C) hx).mpr ha
    exact (congrArg (fun D : Ideal (Poly₂ K) => x ∈ D) (originalCobleAffineConductor_comap K)).mp hh
  have hxF : F x = P := (congrArg f hx).trans he
  obtain ⟨y,hy,hy₀,_⟩ := originalCobleOldCoordinateCenter_conductor_generator K
  have hP₀ : P ≠ 0 := by
    intro hz
    have hbot : I.map F = ⊥ := hP.trans
      ((congrArg (fun z : SrcA K => Ideal.span (Set.singleton z)) hz).trans Ideal.span_singleton_zero)
    have hY : F y ∈ I.map F := Ideal.mem_map_of_mem F hy
    exact hy₀ (Ideal.mem_bot.mp ((congrArg (fun D : Ideal (SrcA K) => F y ∈ D) hbot).mp hY))
  have hx₀ : x ≠ 0 := fun h =>
    hP₀ (hxF.symm.trans ((congrArg F h).trans (map_zero F)))
  exact ⟨⟨x,hxI,hx₀⟩,hxF,fun h => hP₀ (hxF.symm.trans h),
    hP.trans (congrArg (fun z : SrcA K => Ideal.span (Set.singleton z)) hxF.symm)⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
