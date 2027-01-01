import EPIPaperISexticOriginalCobleDVRSecondPhysicalAxisChosen
import EPIPaperISexticOriginalCobleDVRSecondAxisNativeHomogeneousRestriction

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

variable (b : Bool) (T : OriginalCobleDVRSecondPhysicalAxisChosenData K v b)
variable (V : (Y K v).affineOpens) (h : V≤T.r.U)
private abbrev φ := originalCobleDVRSecondNativeCentreRestriction K v h

abbrev originalCobleDVRSecondPhysicalAxisRestrictedScale : (D K v V)ˣ :=
  Units.map (φ K v b T V h).toMonoidHom T.a
abbrev originalCobleDVRSecondPhysicalAxisRestrictedDen : (D K v V)ˣ :=
  Units.map (φ K v b T V h).toMonoidHom T.d

theorem originalCobleDVRSecondPhysicalAxis_restricted_normalizing_scale
    (W : (S K).Opens) (hW : ⊤≤(f K v V)⁻¹ᵁ W) (hX : W≤X K (k b)) :
    (originalCobleDVRSecondPhysicalAxisRestrictedScale K v b T V h : D K v V) *
      (p K v b V W hW hX)^2=(F K v b V W hW hX)^6 := by
  let r := φ K v b T V h
  have hB : O K b≤X K (k b) := inf_le_left
  have hp := originalCobleDVRSecondAxisNativeHomogeneousCoeff_actual_restriction K v h
    (O K b) W T.hV hW (k b) hB hX 20 (P K) (originalCobleGammaBranchPolynomialHomogeneous_grade K)
  have hF := originalCobleDVRSecondAxisNativeHomogeneousCoeff_actual_restriction K v h
    (O K b) W T.hV hW (k b) hB hX 6 (forms K (j b)) (forms_grade K (j b))
  have ha : (T.a : D K v T.r.U)*(p K v b T.r.U (O K b) T.hV hB)^2=
      (F K v b T.r.U (O K b) T.hV hB)^6 := T.hScale
  have hr : r ((T.a : D K v T.r.U)*(p K v b T.r.U (O K b) T.hV hB)^2)=
      r ((F K v b T.r.U (O K b) T.hV hB)^6) := congrArg r ha
  calc
    _ = r ((T.a : D K v T.r.U)*(p K v b T.r.U (O K b) T.hV hB)^2) :=
      ((map_mul r _ _).trans (congrArg₂ (· * ·) rfl
        ((map_pow r _ _).trans (congrArg (·^2) hp)))).symm
    _ = _ := hr
    _ = _ := (map_pow r _ _).trans (congrArg (·^6) hF)

theorem originalCobleDVRSecondPhysicalAxis_restricted_denominator
    (W : (S K).Opens) (hW : ⊤≤(f K v V)⁻¹ᵁ W) (hX : W≤X K (k b)) :
    (originalCobleDVRSecondPhysicalAxisRestrictedDen K v b T V h : D K v V) =
      pole K v b V W hW hX 0*pole K v b V W hW hX 1*pole K v b V W hW hX 2 := by
  let r := φ K v b T V h
  have hB : O K b≤X K (k b) := inf_le_left
  have hp (i : Fin 3) := originalCobleDVRSecondAxisNativePole_actual_restriction K v h
    (O K b) W T.hV hW (k b) hB hX i
  have hd : (T.d : D K v T.r.U)=pole K v b T.r.U (O K b) T.hV hB 0*
      pole K v b T.r.U (O K b) T.hV hB 1*pole K v b T.r.U (O K b) T.hV hB 2 := T.hDen
  change r (T.d : D K v T.r.U)=_
  calc
    _ = r (pole K v b T.r.U (O K b) T.hV hB 0*pole K v b T.r.U (O K b) T.hV hB 1*
      pole K v b T.r.U (O K b) T.hV hB 2) := congrArg r hd
    _ = _ := (map_mul r _ _).trans (congrArg₂ (· * ·)
      ((map_mul r _ _).trans (congrArg₂ (· * ·) (hp 0) (hp 1))) (hp 2))

theorem originalCobleDVRSecondPhysicalAxis_restricted_correction_and_coordinate
    (W : (S K).Opens) (hW : ⊤≤(f K v V)⁻¹ᵁ W) (hX : W≤X K (k b)) :
    let n := originalCobleDVRSecondAxisEulerNumerator K b
    let g₀ := originalCobleDVRSecondPhysicalAxisChosenRead K v b T
    let g₁ := poly K v b V W hW hX
    let d' := originalCobleDVRSecondPhysicalAxisRestrictedDen K v b T V h
    φ K v b T V h (g₀ n*(↑(T.d⁻¹) : D K v T.r.U)) = g₁ n*(↑(d'⁻¹) : D K v V) ∧
    φ K v b T V h ((g₀ Polynomial.X)^2)=(g₁ Polynomial.X)^2 := by
  let r := φ K v b T V h
  let n := originalCobleDVRSecondAxisEulerNumerator K b
  have hB : O K b≤X K (k b) := inf_le_left
  have hp (z : K[X]) := originalCobleDVRSecondAxisNativePolyRead_actual_restriction K v h
    (O K b) W T.hV hW (k b) hB hX z
  change r (poly K v b T.r.U (O K b) T.hV hB n*(↑(T.d⁻¹) : D K v T.r.U))=_ ∧
    r ((poly K v b T.r.U (O K b) T.hV hB Polynomial.X)^2)=_
  exact ⟨(map_mul r _ _).trans (congrArg₂ (· * ·) (hp n) rfl),
    (map_pow r _ _).trans (congrArg (·^2) (hp Polynomial.X))⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
