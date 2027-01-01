import EPIPaperISexticOriginalCobleDVREulerActualLaurentNumerator

/-! The genuine three named poles of the original Coble Euler arc.
The infinity correction, after scaling by y⁴, has a denominator
equal to one at the origin of the reciprocal coordinate. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
open scoped Polynomial
universe u

private theorem reciprocalEulerThreePole {L : Type u} [Field L]
    (a b c y : L) (hy : y ≠ 0)
    (ha : y-a ≠ 0) (hb : y-b ≠ 0) (hc : y-c ≠ 0) :
    y^4*((y-(a+b+c))/((y-a)*(y-b)*(y-c)) - (y⁻¹)^2) =
      (-(a*b+a*c+b*c) + a*b*c*y⁻¹) /
        ((1-a*y⁻¹)*(1-b*y⁻¹)*(1-c*y⁻¹)) := by
  have hX (d : L) (hd : y-d ≠ 0) : 1-d*y⁻¹ ≠ 0 := by
    have h : (y-d)*y⁻¹ = 1-d*y⁻¹ := (sub_mul _ _ _).trans
      (congrArg (fun z : L => z-d*y⁻¹) (mul_inv_cancel₀ hy))
    exact h ▸ mul_ne_zero hd (inv_ne_zero hy)
  have hA := hX a ha
  have hB := hX b hb
  have hC := hX c hc
  field_simp [hy,ha,hb,hc,hA,hB,hC]
  ring

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalCobleDVRActualEulerPrescribedArc_with_numerator :
    let a := originalCobleEulerPoleParameter K 0
    let b := originalCobleEulerPoleParameter K 1
    let c := originalCobleEulerPoleParameter K 2
    ∃ (v : Fin 10 → K × K) (x y z : K),
      (∀ j, originalCobleDVRActualEulerBranchValue K v j = originalCobleEulerThreePoleTarget K x y z j) ∧
      x+y+z=0 ∧ a*x+b*y+c*z=1 ∧ a^2*x+b^2*y+c^2*z=0 ∧
      Polynomial.C x * (Polynomial.X-Polynomial.C b) * (Polynomial.X-Polynomial.C c) +
        Polynomial.C y * (Polynomial.X-Polynomial.C a) * (Polynomial.X-Polynomial.C c) +
        Polynomial.C z * (Polynomial.X-Polynomial.C a) * (Polynomial.X-Polynomial.C b) =
          Polynomial.X - Polynomial.C (a+b+c) := by
  obtain ⟨x,y,z,h₀,h₁,h₂,hN⟩ := originalCobleEulerPoleParameter_weighted_moments K
  obtain ⟨v,hv⟩ := originalCobleDVRActualEulerBranchValue_surjective K
    (originalCobleEulerThreePoleTarget K x y z)
  exact ⟨v,x,y,z,hv,h₀,h₁,h₂,hN⟩

theorem originalCobleActualEuler_three_pole_reciprocal_regular :
    let a := originalCobleEulerPoleParameter K 0
    let b := originalCobleEulerPoleParameter K 1
    let c := originalCobleEulerPoleParameter K 2
    let ι : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
    let coeff : K →+* RatFunc K := ι.comp Polynomial.C
    let Y : RatFunc K := ι Polynomial.X
    let X := Y⁻¹
    let D : K[X] := (1-Polynomial.C a*Polynomial.X)*
      (1-Polynomial.C b*Polynomial.X)*(1-Polynomial.C c*Polynomial.X)
    let N : K[X] := Polynomial.C (-(a*b+a*c+b*c)) + Polynomial.C (a*b*c)*Polynomial.X
    let R := ι (Polynomial.X-Polynomial.C (a+b+c)) /
      ι ((Polynomial.X-Polynomial.C a)*(Polynomial.X-Polynomial.C b)*(Polynomial.X-Polynomial.C c))
    D.eval 0 = 1 ∧ Y^4*(R-X^2) = Polynomial.eval₂ coeff X N / Polynomial.eval₂ coeff X D := by
  dsimp only
  constructor
  · simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_C,
      Polynomial.eval_X,mul_zero,sub_zero,one_mul]
  let η : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
  let C : K →+* RatFunc K := η.comp Polynomial.C
  let Y := η Polynomial.X
  have hmap (p : K[X]) (hp : p ≠ 0) : η p ≠ 0 :=
    fun hz => hp ((RatFunc.algebraMap_injective K) (hz.trans (map_zero η).symm))
  have hY : Y ≠ 0 := hmap Polynomial.X Polynomial.X_ne_zero
  have hSub (a : K) : Y-C a ≠ 0 :=
    fun h => hmap (Polynomial.X-Polynomial.C a) (Polynomial.X_sub_C_ne_zero a)
      ((map_sub η _ _).trans h)
  let a := originalCobleEulerPoleParameter K 0
  let b := originalCobleEulerPoleParameter K 1
  let c := originalCobleEulerPoleParameter K 2
  have h := reciprocalEulerThreePole (C a) (C b) (C c) Y hY (hSub a) (hSub b) (hSub c)
  change
    Y^4*(η (Polynomial.X-Polynomial.C (a+b+c)) /
      η ((Polynomial.X-Polynomial.C a)*(Polynomial.X-Polynomial.C b)*(Polynomial.X-Polynomial.C c))
      - (Y⁻¹)^2) =
      Polynomial.eval₂ C (Y⁻¹)
        (Polynomial.C (-(a*b+a*c+b*c))+Polynomial.C (a*b*c)*Polynomial.X) /
      Polynomial.eval₂ C (Y⁻¹)
        ((1-Polynomial.C a*Polynomial.X)*(1-Polynomial.C b*Polynomial.X)*(1-Polynomial.C c*Polynomial.X))
  simpa only [map_sub η,map_mul η,show ∀ x : K, η (Polynomial.C x) = C x from fun _ => rfl,
    Polynomial.eval₂_add,Polynomial.eval₂_sub,Polynomial.eval₂_mul,
    Polynomial.eval₂_C,Polynomial.eval₂_X,Polynomial.eval₂_one,map_add C,map_mul C,map_neg C] using h

end EPIPaperISexticProj.E0AlgebraicSpecialization
