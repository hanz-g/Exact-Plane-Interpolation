import EPIPaperISexticOriginalCobleDVRSecondPhysicalAxisRestrictedCoefficients

/-! Transport the specific actual axis witness's normalization units
and pole correction to the same physical smaller first affine.  The
normalization of a chosen witness cannot be independently replaced
when comparing its actual Proj arrow. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev S := Proj (grade K)
private abbrev X (k : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X k : Poly K)
private abbrev k (b : Bool) : Fin 2 := if b then 0 else 1
private abbrev j (b : Bool) : Fin 3 := if b then 1 else 2
private abbrev O (b : Bool) := originalCobleDVRSecondPhysicalAxisBaseOpen K b
private abbrev P := originalCobleGammaBranchPolynomialHomogeneous K
private abbrev f (U : (Y K v).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K v U
private abbrev g (U : (Y K v).affineOpens) (W : (S K).Opens) (hW : ⊤≤(f K v U)⁻¹ᵁ W) :=
  originalCobleDVRSecondAxisNativeRead K v U W hW
private abbrev p (b : Bool) (U : (Y K v).affineOpens) (W : (S K).Opens)
    (hW : ⊤≤(f K v U)⁻¹ᵁ W) (hX : W≤X K (k b)) :=
  g K v U W hW (originalCobleGammaBinaryHomogeneousCoeff K (k b) 20 (P K)
    (originalCobleGammaBranchPolynomialHomogeneous_grade K) W hX)
private abbrev F (b : Bool) (U : (Y K v).affineOpens) (W : (S K).Opens)
    (hW : ⊤≤(f K v U)⁻¹ᵁ W) (hX : W≤X K (k b)) :=
  g K v U W hW (originalCobleGammaBinaryHomogeneousCoeff K (k b) 6 (forms K (j b))
    (forms_grade K (j b)) W hX)
private abbrev pole (b : Bool) (U : (Y K v).affineOpens) (W : (S K).Opens)
    (hW : ⊤≤(f K v U)⁻¹ᵁ W) (hX : W≤X K (k b)) (i : Fin 3) :=
  g K v U W hW (originalCobleGammaEulerPoleValue K (k b) i W hX)
private abbrev poly (b : Bool) (U : (Y K v).affineOpens) (W : (S K).Opens)
    (hW : ⊤≤(f K v U)⁻¹ᵁ W) (hX : W≤X K (k b)) :=
  originalCobleDVRSecondAxisNativePolyRead K v U W hW (k b) hX

variable (b : Bool) (T₀ T₁ : OriginalCobleDVRSecondPhysicalAxisChosenData K v b)
variable (V : (Y K v).affineOpens) (h₀ : V≤T₀.r.U) (h₁ : V≤T₁.r.U)
private abbrev φ₀ := originalCobleDVRSecondNativeCentreRestriction K v h₀
private abbrev φ₁ := originalCobleDVRSecondNativeCentreRestriction K v h₁

theorem original_Coble_DVR_same_axis_chosen_restricted_coefficients_equal
    (W : (S K).Opens) (hW : ⊤≤(f K v V)⁻¹ᵁ W) (hX : W≤X K (k b))
    (hP : W≤Proj.basicOpen (grade K) (P K)) :
    let n := originalCobleDVRSecondAxisEulerNumerator K b
    let g₀ := originalCobleDVRSecondPhysicalAxisChosenRead K v b T₀
    let g₁ := originalCobleDVRSecondPhysicalAxisChosenRead K v b T₁
    φ₀ K v b T₀ V h₀ (T₀.a : D K v T₀.r.U) = φ₁ K v b T₁ V h₁ (T₁.a : D K v T₁.r.U) ∧
    φ₀ K v b T₀ V h₀ (g₀ n*(↑(T₀.d⁻¹) : D K v T₀.r.U)) =
      φ₁ K v b T₁ V h₁ (g₁ n*(↑(T₁.d⁻¹) : D K v T₁.r.U)) ∧
    φ₀ K v b T₀ V h₀ ((g₀ Polynomial.X)^2) = φ₁ K v b T₁ V h₁ ((g₁ Polynomial.X)^2) := by
  let d₀ := originalCobleDVRSecondPhysicalAxisRestrictedDen K v b T₀ V h₀
  let d₁ := originalCobleDVRSecondPhysicalAxisRestrictedDen K v b T₁ V h₁
  let N := originalCobleDVRSecondAxisEulerNumerator K b
  let G := poly K v b V W hW hX
  have hUnit : IsUnit (p K v b V W hW hX) :=
    (originalCobleGammaBinaryHomogeneousCoeff_isUnit K (k b) 20 (P K)
      (originalCobleGammaBranchPolynomialHomogeneous_grade K) W hX hP).map (g K v V W hW)
  have ha₀ := originalCobleDVRSecondPhysicalAxis_restricted_normalizing_scale K v b T₀ V h₀ W hW hX
  have ha₁ := originalCobleDVRSecondPhysicalAxis_restricted_normalizing_scale K v b T₁ V h₁ W hW hX
  have ha : (originalCobleDVRSecondPhysicalAxisRestrictedScale K v b T₀ V h₀ : D K v V) =
      (originalCobleDVRSecondPhysicalAxisRestrictedScale K v b T₁ V h₁ : D K v V) :=
    (hUnit.pow 2).mul_right_cancel (ha₀.trans ha₁.symm)
  have hd₀ := originalCobleDVRSecondPhysicalAxis_restricted_denominator K v b T₀ V h₀ W hW hX
  have hd₁ := originalCobleDVRSecondPhysicalAxis_restricted_denominator K v b T₁ V h₁ W hW hX
  have hd : d₀=d₁ := Units.ext (hd₀.trans hd₁.symm)
  obtain ⟨hc₀,hδ₀⟩ := originalCobleDVRSecondPhysicalAxis_restricted_correction_and_coordinate K v b T₀ V h₀ W hW hX
  obtain ⟨hc₁,hδ₁⟩ := originalCobleDVRSecondPhysicalAxis_restricted_correction_and_coordinate K v b T₁ V h₁ W hW hX
  exact ⟨ha,hc₀.trans ((congrArg (fun z : (D K v V)ˣ => G N*(↑(z⁻¹) : D K v V)) hd).trans hc₁.symm),
    hδ₀.trans hδ₁.symm⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
