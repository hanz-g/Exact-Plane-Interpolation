import EPIPaperISexticOriginalCobleDVRSecondWLocalNativeEulerRow
import EPIPaperICobleStandardBinaryEulerLinearRowSupport

/-! The actual normalized finite and reciprocal local Euler axes are
covered by the precise native linear indices on the same original
second exceptional fibre, including the physical complementary
off-A normalizers a,c. The quotient coefficients are literal. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev A (U : (Y K v).affineOpens) := Γ(Y K v,U.val)
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev P (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (R : OriginalCobleDVRSecondWOrderedBinaryReadback K v U t s)
    (a : (D K v U)ˣ) (c δ : D K v U) (b : Bool) :=
  originalCobleDVRSecondW_axisEulerProjection K v U t s R a c δ b

set_option maxRecDepth 1600 in
theorem original_Coble_W_local_finite_normalized_native_rows
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (R : OriginalCobleDVRSecondWOrderedBinaryReadback K v U t s)
    (hI : I K v U = Ideal.span (insert t.val (Set.singleton s.val)))
    (ht : ∀ z : A K v U,s.val*z∈Ideal.span (Set.singleton t.val) → z∈Ideal.span (Set.singleton t.val))
    (hs : ∀ z : A K v U,t.val*z∈Ideal.span (Set.singleton s.val) → z∈Ideal.span (Set.singleton s.val))
    [Nontrivial (D K v U)] (a : (D K v U)ˣ) (c δ : D K v U) :
    let F := P K v U t s R a c δ false
    Nonempty (OriginalCobleWLocalNativeEulerRow K v U t s F 0 (a : D K v U) (-c)) ∧
    Nonempty (OriginalCobleWLocalNativeEulerRow K v U t s F 1 (δ*(a : D K v U)) (1-δ*c)) := by
  let _ : Algebra K (D K v U) := (originalCobleDVRSecondCentreActualKRing K v U).toAlgebra
  let F := P K v U t s R a c δ false
  let E := (standardBinaryAffineNormalizeIso (D K v U) a c).hom ≫
    (standardBinaryEulerChangeIso (D K v U) δ).hom ≫ standardBinaryScalarProjection K (D K v U)
  have hF : F=R.E.hom≫E := original_Coble_W_local_normalized_finite_axis_arrow K v U t s R a c δ
  obtain ⟨h₀,h₁,_⟩ := actual_native_Euler_normalized_rows_nonzero (D K v U) a c δ
  obtain ⟨e₀,e₁⟩ := actual_standardBinaryFiniteAxis_linear_row_preimages K (D K v U) a c δ
  exact ⟨original_Coble_W_local_native_Euler_row_of_linear_form_preimage K v U t s R hI ht hs
      F E hF 0 (a : D K v U) (-c) h₀ e₀,
    original_Coble_W_local_native_Euler_row_of_linear_form_preimage K v U t s R hI ht hs
      F E hF 1 (δ*(a : D K v U)) (1-δ*c) h₁ e₁⟩

set_option maxRecDepth 1600 in
theorem original_Coble_W_local_reciprocal_normalized_native_rows
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (R : OriginalCobleDVRSecondWOrderedBinaryReadback K v U t s)
    (hI : I K v U = Ideal.span (insert t.val (Set.singleton s.val)))
    (ht : ∀ z : A K v U,s.val*z∈Ideal.span (Set.singleton t.val) → z∈Ideal.span (Set.singleton t.val))
    (hs : ∀ z : A K v U,t.val*z∈Ideal.span (Set.singleton s.val) → z∈Ideal.span (Set.singleton s.val))
    [Nontrivial (D K v U)] (a : (D K v U)ˣ) (c δ : D K v U) :
    let F := P K v U t s R a c δ true
    Nonempty (OriginalCobleWLocalNativeEulerRow K v U t s F 0 (δ*(a : D K v U)) (-1-δ*c)) ∧
    Nonempty (OriginalCobleWLocalNativeEulerRow K v U t s F 1 (a : D K v U) (-c)) := by
  let _ : Algebra K (D K v U) := (originalCobleDVRSecondCentreActualKRing K v U).toAlgebra
  let F := P K v U t s R a c δ true
  let E := (standardBinaryAffineNormalizeIso (D K v U) a c).hom ≫
    (standardBinaryEulerInfinityChangeIso (D K v U) δ).hom ≫ standardBinaryScalarProjection K (D K v U)
  have hF : F=R.E.hom≫E := original_Coble_W_local_normalized_reciprocal_axis_arrow K v U t s R a c δ
  obtain ⟨h₁,_,h₀⟩ := actual_native_Euler_normalized_rows_nonzero (D K v U) a c δ
  obtain ⟨e₀,e₁⟩ := actual_standardBinaryReciprocalAxis_linear_row_preimages K (D K v U) a c δ
  exact ⟨original_Coble_W_local_native_Euler_row_of_linear_form_preimage K v U t s R hI ht hs
      F E hF 0 (δ*(a : D K v U)) (-1-δ*c) h₀ e₀,
    original_Coble_W_local_native_Euler_row_of_linear_form_preimage K v U t s R hI ht hs
      F E hF 1 (a : D K v U) (-c) h₁ e₁⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
