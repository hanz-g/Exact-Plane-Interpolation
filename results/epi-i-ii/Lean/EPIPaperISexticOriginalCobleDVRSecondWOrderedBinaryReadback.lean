import EPIPaperISexticOriginalCobleDVRSecondGlobalWLocallyBinaryProj
import EPIPaperICobleSecondNativeExceptionalBinaryReadback

/-! The actual pullback of the global W to one actual affine chart
of Γ has ordered native binary coordinates. Unlike the earlier
existential relative Proj comparison this keeps both affine readbacks;
the pair can be the Euler (L,M), not necessarily the order (τ,g). -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev A (U : (Y K v).affineOpens) := Γ(Y K v,U.val)
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev j := originalCobleDVRSecondCenterAffineChart K v
private abbrev p := originalCobleDVRSecondGlobalWToGamma K v

structure OriginalCobleDVRSecondWOrderedBinaryReadback
    (U : (Y K v).affineOpens) (L M : actualReesIndex (I K v U)) where
  E : pullback (j K v U) (p K v) ≅ standardBinaryProj (D K v U)
  e₀ : nativeExceptionalChartRing (I K v U) L ≃+* (D K v U)[X]
  e₁ : nativeExceptionalChartRing (I K v U) M ≃+* (D K v U)[X]
  u₀ : standardBinaryChartRing (D K v U) 0 ≃+* (D K v U)[X]
  u₁ : standardBinaryChartRing (D K v U) 1 ≃+* (D K v U)[X]
  e₀C : ∀ c : D K v U, e₀ (nativeExceptionalChartBase (I K v U) L c) = Polynomial.C c
  e₁C : ∀ c : D K v U, e₁ (nativeExceptionalChartBase (I K v U) M c) = Polynomial.C c
  e₀X : e₀ (nativeExceptionalChartQuotient (I K v U) L (reesChartRatio (I K v U) L M)) = Polynomial.X
  e₁X : e₁ (nativeExceptionalChartQuotient (I K v U) M (reesChartRatio (I K v U) M L)) = Polynomial.X
  u₀C : ∀ c : D K v U, u₀ (algebraMap (D K v U) (standardBinaryChartRing (D K v U) 0) c) = Polynomial.C c
  u₁C : ∀ c : D K v U, u₁ (algebraMap (D K v U) (standardBinaryChartRing (D K v U) 1) c) = Polynomial.C c
  u₀X : u₀ (TauCeti.MvPolynomial.awayXRatio (0 : Fin 2) (0 : Fin 2).rev) = Polynomial.X
  u₁X : u₁ (TauCeti.MvPolynomial.awayXRatio (1 : Fin 2) (1 : Fin 2).rev) = Polynomial.X
  left_eq : nativeExceptionalFibreChart (I K v U) L ≫
      (originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K v U).isoPullback.hom ≫ E.hom =
      (exceptionalBinaryChartIso e₀ u₀).hom ≫ standardBinaryChartArrow (D K v U) 0
  right_eq : nativeExceptionalFibreChart (I K v U) M ≫
      (originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K v U).isoPullback.hom ≫ E.hom =
      (exceptionalBinaryChartIso e₁ u₁).hom ≫ standardBinaryChartArrow (D K v U) 1
  over : E.hom ≫ standardBinaryProjection (D K v U) = pullback.fst (j K v U) (p K v)

theorem originalCobleDVRSecondGlobalW_ordered_binary_original_chart
    (U : (Y K v).affineOpens) (hD : IsDomain (A K v U))
    (L M : actualReesIndex (I K v U))
    (hI : I K v U = Ideal.span (insert L.val (Set.singleton M.val)))
    (hL : ∀ z : A K v U, M.val*z ∈ Ideal.span (Set.singleton L.val) →
      z ∈ Ideal.span (Set.singleton L.val))
    (hM : ∀ z : A K v U, L.val*z ∈ Ideal.span (Set.singleton M.val) →
      z ∈ Ideal.span (Set.singleton M.val)) :
    Nonempty (OriginalCobleDVRSecondWOrderedBinaryReadback K v U L M) := by
  let J := I K v U
  have hI₀ : J = seamPairIdeal L.val M.val := hI
  have hI₁ : J = seamPairIdeal M.val L.val := hI₀.trans (seamPairIdeal_symm _ _)
  have hCover := nativeExceptionalFibreTwoCharts_covering J L M
    (actualRees_pair_opens_cover J L.val M.val hI.symm L.property.1 M.property.1)
  obtain ⟨e₀,he₀,hx₀⟩ :=
    @nativeExceptionalChart_polynomial_of_actualPair (A K v U) _ hD J L.val M.val
      hI₀ L M rfl rfl hL
  obtain ⟨e₁,he₁,hx₁⟩ :=
    @nativeExceptionalChart_polynomial_of_actualPair (A K v U) _ hD J M.val L.val
      hI₁ M L rfl rfl hM
  obtain ⟨F,u₀,u₁,hu₀,hu₁,huX₀,huX₁,hF₀,hF₁,hF⟩ :=
    nativeExceptionalFibre_iso_binaryProj_with_polynomial_arrows J L M hCover e₀ e₁ he₀ he₁ hx₀ hx₁
  let h := originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K v U
  let hW := h.isoPullback
  let E := hW.symm ≪≫ F
  refine ⟨⟨E,e₀,e₁,u₀,u₁,he₀,he₁,hx₀,hx₁,hu₀,hu₁,huX₀,huX₁,?_,?_,?_⟩⟩
  · change nativeExceptionalFibreChart J L ≫ hW.hom ≫ hW.inv ≫ F.hom = _
    exact (congrArg (fun z => nativeExceptionalFibreChart J L ≫ z)
      (Iso.hom_inv_id_assoc hW F.hom)).trans hF₀
  · change nativeExceptionalFibreChart J M ≫ hW.hom ≫ hW.inv ≫ F.hom = _
    exact (congrArg (fun z => nativeExceptionalFibreChart J M ≫ z)
      (Iso.hom_inv_id_assoc hW F.hom)).trans hF₁
  · change (hW.inv ≫ F.hom) ≫ standardBinaryProjection (D K v U) = _
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun z => hW.inv ≫ z) hF).trans h.isoPullback_inv_fst)

end EPIPaperISexticProj.E0AlgebraicSpecialization
