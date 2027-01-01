import EPIPaperISexticOriginalCobleWLocalNativeEulerRowPrescribedIndex
import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteNormalizedNativeRows
import EPIPaperISexticOriginalCobleDVRActualGammaAReciprocalNormalizedNativeRows
import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteNativeProjectedRatio
import EPIPaperISexticOriginalCobleDVRActualGammaAReciprocalNativeCorrectedRow

/-! Select the original actual Γ_A rows with the exact previously
read native fractions, retaining both row records (support, lifts and
exact native index) for use in the original all-row atlas. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev A := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (a : A K) := originalCobleDVRActualGammaAFrameUnitOpen K a
private abbrev I (a : A K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K a)
private abbrev B (a : A K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K a)
private abbrev Q (a : A K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K a
private abbrev P (a : A K) (q : Q K a) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K a q
private abbrev δ (a : A K) := originalCobleDVRActualGammaAFiniteEulerDelta K a
private abbrev δ' (a : A K) := originalCobleDVRActualGammaAReciprocalEulerDelta K a
private abbrev PA (a : A K) (q : Q K a) :=
  originalCobleDVRSecondW_axisEulerProjection K (v K) (U K a) q.t q.s q.R 1 0 (δ K a) false
private abbrev PR (a : A K) (q : Q K a) (p : P K a q) :=
  originalCobleDVRSecondW_axisEulerProjection K (v K) (U K a) q.t p.s p.R 1 0 (δ' K a) true
private abbrev FRow (a : A K) (q : Q K a) (i : Fin 2) :=
  OriginalCobleWLocalNativeEulerRow K (v K) (U K a) q.t q.s (PA K a q) i
    (if i=0 then 1 else δ K a) (if i=0 then 0 else 1)
private abbrev RRow (a : A K) (q : Q K a) (p : P K a q) (i : Fin 2) :=
  OriginalCobleWLocalNativeEulerRow K (v K) (U K a) q.t p.s (PR K a q p) i
    (if i=0 then δ' K a else 1) (if i=0 then -1 else 0)

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_GammaA_prescribed_finite_rows
    (a : A K) (q : Q K a) :
    ∃ r₀ : FRow K a q 0, ∃ r₁ : FRow K a q 1,
      r₀.index=q.s ∧ r₁.index=originalCobleDVRActualGammaAFiniteCorrectedNativeRow K a q := by
  let _ : Algebra K (B K a) := (originalCobleDVRSecondCentreActualKRing K (v K) (U K a)).toAlgebra
  let E := (standardBinaryAffineNormalizeIso (B K a) (1 : (B K a)ˣ) 0).hom ≫
    (standardBinaryEulerChangeIso (B K a) (δ K a)).hom ≫ standardBinaryScalarProjection K (B K a)
  have hE : PA K a q=q.R.E.hom≫E :=
    original_Coble_W_local_normalized_finite_axis_arrow K (v K) (U K a) q.t q.s q.R 1 0 (δ K a)
  obtain ⟨hI,_,_⟩ := original_Coble_DVR_GammaA_ordered_native_pair_exact K a q
  obtain ⟨h₀,h₁⟩ := actual_standardBinaryFiniteAxis_linear_row_preimages K (B K a) 1 0 (δ K a)
  let D := (originalCobleDVRActualGammaAFrameUnitSection K a a.y)^2
  let J := I K a
  let n := originalCobleDVRActualGammaAFiniteCorrectedNativeRow K a q
  have hn : n.val=D*q.s.val+1*q.t.val := by
    change q.t.val+D*q.s.val=D*q.s.val+1*q.t.val
    rw [one_mul,add_comm]
  have h0 : q.s.val=1*q.s.val+0*q.t.val := by rw [one_mul,zero_mul,add_zero]
  have e0 : E ⁻¹ᵁ Proj.basicOpen (grade K) (MvPolynomial.X (0 : Fin 2))=
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (B K a))
        (MvPolynomial.C (1 : B K a)*MvPolynomial.X (1 : Fin 2)+MvPolynomial.C 0*MvPolynomial.X 0) := by
    simpa only [Units.val_one,neg_zero] using h₀
  have e1 : E ⁻¹ᵁ Proj.basicOpen (grade K) (MvPolynomial.X (1 : Fin 2))=
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (B K a))
        (MvPolynomial.C (δ K a)*MvPolynomial.X (1 : Fin 2)+MvPolynomial.C 1*MvPolynomial.X 0) := by
    simpa only [Units.val_one,mul_one,mul_zero,sub_zero] using h₁
  let r₀ := originalCobleWLocalNativeEulerRow_from_prescribed_index K (v K) (U K a) q.t q.s q.s
    q.R hI (PA K a q) E hE 0 1 0 1 0 (map_one (Ideal.Quotient.mk J)) (map_zero (Ideal.Quotient.mk J)) h0 e0
  let r₁ := originalCobleWLocalNativeEulerRow_from_prescribed_index K (v K) (U K a) q.t q.s n
    q.R hI (PA K a q) E hE 1 (δ K a) 1 D 1 rfl (map_one (Ideal.Quotient.mk J)) hn e1
  exact ⟨r₀,r₁,rfl,rfl⟩

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_GammaA_prescribed_reciprocal_rows
    (a : A K) (q : Q K a) (p : P K a q) :
    ∃ r₀ : RRow K a q p 0, ∃ r₁ : RRow K a q p 1,
      r₀.index=originalCobleDVRActualGammaAReciprocalCorrectedNativeRow K a q p ∧ r₁.index=p.s := by
  let _ : Algebra K (B K a) := (originalCobleDVRSecondCentreActualKRing K (v K) (U K a)).toAlgebra
  let E := (standardBinaryAffineNormalizeIso (B K a) (1 : (B K a)ˣ) 0).hom ≫
    (standardBinaryEulerInfinityChangeIso (B K a) (δ' K a)).hom ≫ standardBinaryScalarProjection K (B K a)
  have hE : PR K a q p=p.R.E.hom≫E :=
    original_Coble_W_local_normalized_reciprocal_axis_arrow K (v K) (U K a)
      q.t p.s p.R 1 0 (δ' K a)
  obtain ⟨hI,_,_⟩ := original_Coble_DVR_GammaA_reciprocal_ordered_native_pair_exact K a q p
  obtain ⟨h₀,h₁⟩ := actual_standardBinaryReciprocalAxis_linear_row_preimages K (B K a) 1 0 (δ' K a)
  let J := I K a
  let D := (originalCobleDVRActualGammaAReciprocalCoordinateLift K a)^2
  let n := originalCobleDVRActualGammaAReciprocalCorrectedNativeRow K a q p
  have hδ : Ideal.Quotient.mk J D=δ' K a :=
    (map_pow (Ideal.Quotient.mk J) _ _).trans
      (congrArg (·^2) (originalCobleDVRActualGammaA_reciprocal_lift_eq K a))
  have hn : n.val=D*p.s.val+(-1)*q.t.val := by
    change D*p.s.val-q.t.val=D*p.s.val+(-1)*q.t.val
    rw [neg_one_mul,sub_eq_add_neg]
  have h1 : p.s.val=1*p.s.val+0*q.t.val := by rw [one_mul,zero_mul,add_zero]
  have e0 : E ⁻¹ᵁ Proj.basicOpen (grade K) (MvPolynomial.X (0 : Fin 2))=
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (B K a))
        (MvPolynomial.C (δ' K a)*MvPolynomial.X (1 : Fin 2)+MvPolynomial.C (-1)*MvPolynomial.X 0) := by
    simpa only [Units.val_one,mul_one,mul_zero,sub_zero] using h₀
  have e1 : E ⁻¹ᵁ Proj.basicOpen (grade K) (MvPolynomial.X (1 : Fin 2))=
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (B K a))
        (MvPolynomial.C (1 : B K a)*MvPolynomial.X (1 : Fin 2)+MvPolynomial.C 0*MvPolynomial.X 0) := by
    simpa only [Units.val_one,neg_zero] using h₁
  let r₀ := originalCobleWLocalNativeEulerRow_from_prescribed_index K (v K) (U K a) q.t p.s n
    p.R hI (PR K a q p) E hE 0 (δ' K a) (-1) D (-1) hδ
    ((map_neg (Ideal.Quotient.mk J) 1).trans (congrArg Neg.neg (map_one (Ideal.Quotient.mk J)))) hn e0
  let r₁ := originalCobleWLocalNativeEulerRow_from_prescribed_index K (v K) (U K a) q.t p.s p.s
    p.R hI (PR K a q p) E hE 1 1 0 1 0 (map_one (Ideal.Quotient.mk J)) (map_zero (Ideal.Quotient.mk J)) h1 e1
  exact ⟨r₀,r₁,rfl,rfl⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
