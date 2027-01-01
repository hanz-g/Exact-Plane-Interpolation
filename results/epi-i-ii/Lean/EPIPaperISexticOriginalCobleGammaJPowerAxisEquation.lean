import EPIPaperISexticOriginalCobleGammaBinaryJP20Iso

/-! The same literal original J image on binary Gamma is cut by
P20/f^20 on every degree-one chart. Every actual ideal power has
the corresponding regular power generator, without a new atlas
or a regularity assumption at a marked closed point. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.IdealSheafData
open EPI.ProjNegativeHomogeneousMultiplication
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev X := Proj (grade K)
private abbrev I := originalCobleGammaBinaryOldIdeal K
private abbrev P := originalCobleGammaBranchPolynomialHomogeneous K
private abbrev fP := originalCobleGammaBinaryP20Multiplication K

private theorem same_J_native_multiplication_range_inj (U : (X K).Opens) :
    Function.Injective ((fP K).app U) ∧
      Set.range ((fP K).app U) = ((I K).sections U : Set Γ(X K,U)) := by
  obtain ⟨E,hE⟩ := actual_original_Coble_binary_J_is_negative_twenty_over_structure K
  let u := E.hom.app U
  have hu := ConcreteCategory.bijective_of_isIso u
  have h (s : Γ(Proj.twistingSheaf (grade K) (-20),U)) :
      (I K).sheafι.app U (u s) = (fP K).app U s :=
    ConcreteCategory.congr_hom (congrArg (fun q : Proj.twistingSheaf (grade K) (-20) ⟶
      SheafOfModules.unit (X K).ringCatSheaf => q.app U) hE) s
  refine ⟨?_,?_⟩
  · intro s t hs
    exact hu.1 ((I K).sheafι_app_injective U ((h s).trans (hs.trans (h t).symm)))
  · ext c
    constructor
    · rintro ⟨s,rfl⟩
      exact h s ▸ (I K).sheafι_app_mem U (u s)
    · intro hc
      obtain ⟨s,hs⟩ := hu.2 ((I K).sectionMk c hc)
      exact ⟨s,(h s).symm.trans ((congrArg ((I K).sheafι.app U).hom hs).trans
        ((I K).sheafι_app_sectionMk c hc))⟩

abbrev originalCobleGammaJDegreeOneCoeff (U : (X K).Opens)
    (f : Poly K) (hf : f ∈ grade K 1) (hU : U ≤ Proj.basicOpen (grade K) f) : Γ(X K,U) :=
  (X K).presheaf.map (homOfLE hU).op (Proj.awayToSection (grade K) f
    (Away.mk (grade K) hf 20 (P K) (by simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using
      originalCobleGammaBranchPolynomialHomogeneous_grade K)))

private theorem native_J_principal_axis (U : (X K).affineOpens)
    (f : Poly K) (hf : f ∈ grade K 1) (hU : U.val ≤ Proj.basicOpen (grade K) f) :
    let c := originalCobleGammaJDegreeOneCoeff K U.val f hf hU
    IsRegular c ∧ (I K).ideal U = Ideal.span (Set.singleton c) := by
  let c := originalCobleGammaJDegreeOneCoeff K U.val f hf hU
  let hP := originalCobleGammaBranchPolynomialHomogeneous_grade K
  have hF : U.val ≤ Proj.basicOpen (grade K) (f^20) :=
    hU.trans (Proj.basicOpen_pow (grade K) f 20 (by decide)).ge
  have hdeg : f^20 ∈ grade K 20 := by
    simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using SetLike.pow_mem_graded 20 hf
  let e := negativeHomogeneousFrameLinearEquiv (grade K) hdeg hF
  let w := EPI.ProjHomogeneousSectionFrame.inverseHomogeneousFrame (grade K) (f^20) hdeg hF
  have hCoeff : negativeHomogeneousActualChartCoeff (grade K) hdeg hF (P K) hP = c :=
    actual_powered_denominator_section (grade K) hf hdeg hP U.val hF hU
  obtain ⟨hInj,hRange⟩ := same_J_native_multiplication_range_inj K U.val
  have hframe : (fP K).app U.val w = c :=
    (negativeHomogeneousMultiplication_on_inverse_frame (grade K) hdeg hF (P K) hP).trans hCoeff
  have hfrm (r : Γ(X K,U.val)) : (fP K).app U.val (e r) = r*c := by
    change (fP K).app U.val (r • w) = r*c
    exact (Scheme.Modules.Hom.app_smul (U := U.val) (fP K) r w).trans
      (congrArg (fun q : Γ(X K,U.val) => r * q) hframe)
  have hReg : IsRegular c := by
    apply (Commute.isRegular_iff (fun r => mul_comm c r)).mpr
    intro r z hr
    exact e.injective (hInj ((hfrm r).trans ((mul_comm r c).trans
      (hr.trans ((mul_comm c z).trans (hfrm z).symm)))))
  have h01 : ((I K).ideal U : Set Γ(X K,U.val)) =
      ((I K).sections U.val : Set Γ(X K,U.val)) :=
    congrArg (fun J : Ideal Γ(X K,U.val) => (J : Set Γ(X K,U.val))) ((I K).sections_eq_ideal U).symm
  have h12 : ((I K).sections U.val : Set Γ(X K,U.val)) =
      Set.range ((fP K).app U.val) := hRange.symm
  have h23 : Set.range ((fP K).app U.val) = (Ideal.span (Set.singleton c) : Set Γ(X K,U.val)) :=
    (negativeHomogeneousMultiplication_range_on_actual_chart (grade K) hdeg hF (P K) hP).trans
      (congrArg (fun b : Γ(X K,U.val) => (Ideal.span (Set.singleton b) : Set Γ(X K,U.val))) hCoeff)
  exact ⟨hReg,SetLike.coe_injective (Eq.trans h01 (Eq.trans h12 h23))⟩

theorem original_Coble_Gamma_J_power_principal_on_actual_degree_one_chart
    (U : (X K).affineOpens) (f : Poly K) (hf : f ∈ grade K 1)
    (hU : U.val ≤ Proj.basicOpen (grade K) f) (m : ℕ) :
    let c := originalCobleGammaJDegreeOneCoeff K U.val f hf hU
    IsRegular (c^m) ∧ ((I K)^m).ideal U = Ideal.span (Set.singleton (c^m)) := by
  let c := originalCobleGammaJDegreeOneCoeff K U.val f hf hU
  obtain ⟨hReg,hJ⟩ := native_J_principal_axis K U f hf hU
  refine ⟨IsRegular.pow m hReg,?_⟩
  change ((I K).ideal U)^m = Ideal.span (Set.singleton (c^m))
  rw [hJ]
  exact Ideal.span_singleton_pow c m

end EPIPaperISexticProj.E0AlgebraicSpecialization
