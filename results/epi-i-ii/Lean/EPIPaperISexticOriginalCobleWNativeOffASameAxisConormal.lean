import EPIPaperISexticOriginalCobleWActualEulerNativeRowChoice
import EPIPaperISexticOriginalCobleDVRSecondPhysicalAxisSameAxisCoefficients
import EPIPaperISexticOriginalCobleDVRSecondPhysicalAxisSameAxisNativePair
import EPIPaperICobleNativeLinearRowConormalScale

/-! Arbitrary lifted rows from two genuinely chosen complementary
physical axes with the same binary axis index are equal in the
actual common centre conormal module. This uses the literal same
fixed F_j and τ, the actual normalized coefficient uniqueness, and
the exact stored row value/lift equations. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

private def rowCoeffs {A : Type u} [CommRing A] (b : Bool) (i : Fin 2) (a c δ : A) : A×A :=
  (if b then if i=0 then δ*a else a else if i=0 then a else δ*a,
    if b then if i=0 then -1-δ*c else -c else if i=0 then -c else 1-δ*c)

private theorem rowCoeffs_map {A D : Type u} [CommRing A] [CommRing D] (φ : A →+* D)
    (b : Bool) (i : Fin 2) (a c δ : A) :
    (φ (rowCoeffs b i a c δ).1,φ (rowCoeffs b i a c δ).2) =
      rowCoeffs b i (φ a) (φ c) (φ δ) := by
  cases b <;> fin_cases i <;> simp [rowCoeffs]

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev D (U : (Y K).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K (v K) U
private abbrev J (U : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal U
private abbrev T (b : Bool) := OriginalCobleDVRSecondPhysicalAxisChosenData K (v K) b
private abbrev k (b : Bool) : Fin 2 := if b then 0 else 1
private abbrev X (b : Bool) := Proj.basicOpen (grade K) (MvPolynomial.X (k b) : Poly K)
private abbrev f (U : (Y K).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K (v K) U
private abbrev P := originalCobleGammaBranchPolynomialHomogeneous K
private abbrev c (b : Bool) (S : T K b) := (originalCobleDVRSecondPhysicalAxisChosenRead K (v K) b S)
    (originalCobleDVRSecondAxisEulerNumerator K b) * (↑(S.d⁻¹) : D K S.r.U)
private abbrev δ (b : Bool) (S : T K b) :=
  ((originalCobleDVRSecondPhysicalAxisChosenRead K (v K) b S) Polynomial.X)^2
private abbrev ρ {U V : (Y K).affineOpens} (h : V≤U) := (originalCobleDVRSecondAffineRestriction K (v K) h).hom
private abbrev φ {U V : (Y K).affineOpens} (h : V≤U) := originalCobleDVRSecondNativeCentreRestriction K (v K) h

set_option maxRecDepth 1600 in
theorem original_Coble_W_same_offA_axis_actual_native_row_conormal
    (b : Bool) (i : Fin 2) (T₀ T₁ : T K b)
    (R₀ : OriginalCobleWActualOffARow K b T₀ i) (R₁ : OriginalCobleWActualOffARow K b T₁ i)
    (V : (Y K).affineOpens) (h₀ : V≤T₀.r.U) (h₁ : V≤T₁.r.U)
    (W : (Proj (grade K)).Opens) (hW : ⊤≤(f K V)⁻¹ᵁ W) (hX : W≤X K b)
    (hP : W≤Proj.basicOpen (grade K) (P K)) :
    ρ K h₁ R₁.index.val-ρ K h₀ R₀.index.val∈(J K V)^2 := by
  let q := Ideal.Quotient.mk (J K V)
  let ρ₀ := ρ K h₀
  let ρ₁ := ρ K h₁
  let φ₀ := φ K h₀
  let φ₁ := φ K h₁
  let a₀ := (T₀.a : D K T₀.r.U)
  let a₁ := (T₁.a : D K T₁.r.U)
  let C₀ := rowCoeffs b i a₀ (c K b T₀) (δ K b T₀)
  let C₁ := rowCoeffs b i a₁ (c K b T₁) (δ K b T₁)
  obtain ⟨ha,hc,hδ⟩ := original_Coble_DVR_same_axis_chosen_restricted_coefficients_equal K (v K)
    b T₀ T₁ V h₀ h₁ W hW hX hP
  have hL : (φ₀ C₀.1,φ₀ C₀.2)=(φ₁ C₁.1,φ₁ C₁.2) :=
    (rowCoeffs_map φ₀ b i a₀ (c K b T₀) (δ K b T₀)).trans
      ((congrArg (fun z => rowCoeffs b i z (φ₀ (c K b T₀)) (φ₀ (δ K b T₀))) ha).trans
        ((congrArg (fun z => rowCoeffs b i (φ₁ a₁) z (φ₀ (δ K b T₀))) hc).trans
          ((congrArg (fun z => rowCoeffs b i (φ₁ a₁) (φ₁ (c K b T₁)) z) hδ).trans
            (rowCoeffs_map φ₁ b i a₁ (c K b T₁) (δ K b T₁)).symm)))
  have hA₀ : q (ρ₀ R₀.left)=φ₀ C₀.1 :=
    (originalCobleDVRSecondNativeCentreRestriction_mk K (v K) h₀ R₀.left).symm.trans
      (congrArg φ₀ R₀.left_read)
  have hA₁ : q (ρ₁ R₁.left)=φ₁ C₁.1 :=
    (originalCobleDVRSecondNativeCentreRestriction_mk K (v K) h₁ R₁.left).symm.trans
      (congrArg φ₁ R₁.left_read)
  have hB₀ : q (ρ₀ R₀.right)=φ₀ C₀.2 :=
    (originalCobleDVRSecondNativeCentreRestriction_mk K (v K) h₀ R₀.right).symm.trans
      (congrArg φ₀ R₀.right_read)
  have hB₁ : q (ρ₁ R₁.right)=φ₁ C₁.2 :=
    (originalCobleDVRSecondNativeCentreRestriction_mk K (v K) h₁ R₁.right).symm.trans
      (congrArg φ₁ R₁.right_read)
  let s := ρ₀ T₀.r.tg.val
  let t := ρ₀ T₀.r.tτ.val
  obtain ⟨ht,hs⟩ := original_Coble_DVR_same_axis_chosen_native_pair_restrictions_equal K (v K) b T₀ T₁ V h₀ h₁
  have hsI : s∈J K V := (congrArg (fun L : Ideal Γ(Y K,V.val) => s∈L)
    (originalCobleDVRSecondCentre_restriction_eq K (v K) h₀)).mp (Ideal.mem_map_of_mem _ T₀.r.tg.property.1)
  have htI : t∈J K V := (congrArg (fun L : Ideal Γ(Y K,V.val) => t∈L)
    (originalCobleDVRSecondCentre_restriction_eq K (v K) h₀)).mp (Ideal.mem_map_of_mem _ T₀.r.tτ.property.1)
  have hr₀ : ρ₀ R₀.index.val=ρ₀ R₀.left*s+ρ₀ R₀.right*t := by
    rw [R₀.index_eq,map_add,map_mul,map_mul]
  have hr₁ : ρ₁ R₁.index.val=ρ₁ R₁.left*s+ρ₁ R₁.right*t := by
    rw [R₁.index_eq,map_add,map_mul,map_mul,←hs,←ht]
  rw [hr₀,hr₁]
  exact actual_native_linear_row_conormal_same_lifts (J K V) s t (ρ₀ R₀.left) (ρ₀ R₀.right)
    (ρ₁ R₁.left) (ρ₁ R₁.right) hsI htI
      (hA₁.trans ((congrArg Prod.fst hL).symm.trans hA₀.symm))
      (hB₁.trans ((congrArg Prod.snd hL).symm.trans hB₀.symm))

end EPIPaperISexticProj.E0AlgebraicSpecialization
