import EPIPaperISexticOriginalCobleActualTranslatedEulerMoment
import EPIPaperISexticOriginalCobleActualEulerSameArcRationalCech

/-! Choose new velocities on the same twenty branches using the shifted Laurent class. The
resulting regular germs lie in the normalization field. A translated seam also requires
compatible frames and gluing. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
open scoped Polynomial BigOperators
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev η : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
private abbrev a := originalCobleEulerPoleParameter K 0
private abbrev b := originalCobleEulerPoleParameter K 1
private abbrev c := originalCobleEulerPoleParameter K 2
private abbrev f (r : K) : K[X] := Polynomial.X-Polynomial.C r

def originalCobleActualTranslatedEulerThreePoleRational (shift : K) : RatFunc K :=
  η K (f K (a K+b K+c K+2*shift)) / η K (f K (a K)*f K (b K)*f K (c K))

theorem originalCobleActualTranslatedEulerThreePoleTarget_rational_read
    (shift x y z : K)
    (hN : Polynomial.C x*f K (b K)*f K (c K) +
        Polynomial.C y*f K (a K)*f K (c K) +
        Polynomial.C z*f K (a K)*f K (b K) = f K (a K+b K+c K+2*shift)) :
    originalCobleActualABranchRationalCorrection K (originalCobleEulerThreePoleTarget K x y z) =
      originalCobleActualTranslatedEulerThreePoleRational K shift := by
  classical
  let j₀ := originalCobleEulerPoleIndex 0
  let j₁ := originalCobleEulerPoleIndex 1
  let j₂ := originalCobleEulerPoleIndex 2
  let χ := originalCobleEulerThreePoleTarget K x y z
  let T := originalCobleActualABranchPole K χ
  let S : Finset ActualE0BranchIndex := {j₀,j₁,j₂}
  have h01 : j₀ ≠ j₁ := by decide
  have h02 : j₀ ≠ j₂ := by decide
  have h12 : j₁ ≠ j₂ := by decide
  have hx : χ j₀ = x := by simp [χ,j₀,originalCobleEulerThreePoleTarget]
  have hy : χ j₁ = y := by
    simp [χ,j₁,originalCobleEulerThreePoleTarget,show originalCobleEulerPoleIndex 1 ≠ originalCobleEulerPoleIndex 0 from h01.symm]
  have hz : χ j₂ = z := by
    simp [χ,j₂,originalCobleEulerThreePoleTarget,
      show originalCobleEulerPoleIndex 2 ≠ originalCobleEulerPoleIndex 0 from h02.symm,
      show originalCobleEulerPoleIndex 2 ≠ originalCobleEulerPoleIndex 1 from h12.symm]
  have hOut (j : ActualE0BranchIndex) (hj : j ∉ S) : T j = 0 := by
    have e₀ : j ≠ j₀ := fun e => hj (e.symm ▸ (show j₀∈S by simp [S]))
    have e₁ : j ≠ j₁ := fun e => hj (e.symm ▸ (show j₁∈S by simp [S]))
    have e₂ : j ≠ j₂ := fun e => hj (e.symm ▸ (show j₂∈S by simp [S]))
    have hzero : χ j=0 := by
      simp [χ,originalCobleEulerThreePoleTarget,show j ≠ originalCobleEulerPoleIndex 0 from e₀,
        show j ≠ originalCobleEulerPoleIndex 1 from e₁,show j ≠ originalCobleEulerPoleIndex 2 from e₂]
    change η K (Polynomial.C (χ j)) / _ = 0
    rw [hzero,map_zero,map_zero,zero_div]
  have hS : (∑ j ∈ S, T j) = ∑ j : ActualE0BranchIndex, T j :=
    Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => hOut j hj)
  have hS0 : j₀ ∉ ({j₁,j₂} : Finset ActualE0BranchIndex) := by simp [h01,h02]
  have hS1 : j₁ ∉ ({j₂} : Finset ActualE0BranchIndex) := by simp [h12]
  have hSplit : (∑ j ∈ S, T j) = T j₀+T j₁+T j₂ := by
    simp only [S,Finset.sum_insert hS0,Finset.sum_insert hS1,Finset.sum_singleton,add_assoc]
  let X := η K (Polynomial.C x)
  let Y := η K (Polynomial.C y)
  let Z := η K (Polynomial.C z)
  let A := η K (f K (a K))
  let B := η K (f K (b K))
  let C := η K (f K (c K))
  have ht₀ : T j₀ = X/A := congrArg (fun v : K => η K (Polynomial.C v)/A) hx
  have ht₁ : T j₁ = Y/B := congrArg (fun v : K => η K (Polynomial.C v)/B) hy
  have ht₂ : T j₂ = Z/C := congrArg (fun v : K => η K (Polynomial.C v)/C) hz
  have hDen (t : K) : η K (f K t)≠0 := fun e => Polynomial.X_sub_C_ne_zero t
    ((RatFunc.algebraMap_injective K) (e.trans (map_zero (η K)).symm))
  have hA : A≠0 := hDen (a K)
  have hB : B≠0 := hDen (b K)
  have hC : C≠0 := hDen (c K)
  have hN' : X*B*C+Y*A*C+Z*A*B = η K (f K (a K+b K+c K+2*shift)) := by
    simpa only [map_add (η K),map_mul (η K)] using (congrArg (fun u : K[X] => η K u) hN)
  have hD' : η K (f K (a K)*f K (b K)*f K (c K)) = A*B*C := by
    simp only [map_mul (η K),A,B,C]
  change (∑ j : ActualE0BranchIndex, T j) = _
  calc
    _ = _ := hS.symm.trans hSplit
    _ = X/A+Y/B+Z/C := by rw [ht₀,ht₁,ht₂]
    _ = (X*B*C+Y*A*C+Z*A*B)/(A*B*C) := by field_simp [hA,hB,hC]
    _ = _ := congrArg₂ (· / ·) hN' hD'.symm

theorem originalCobleDVRActual_sameTranslatedArc_threePole_germs (shift : K) :
    ∃ v : Fin 10 → K × K, ∀ (i : Fin 10) (b₀ : Bool),
      let j : ActualE0BranchIndex := (b₀,originalCobleFinTenOrder i)
      ∃ e : Localization.AtPrime (originalCobleActualABranchPrime K j).asIdeal,
        originalCobleActualABranchGermRational K j e =
          originalCobleDVRActualNormalizedDirectionalRational K v i -
            originalCobleActualTranslatedEulerThreePoleRational K shift := by
  obtain ⟨x,y,z,_,_,_,hN⟩ := originalCobleEulerPoleParameter_translated_weighted_moments K shift
  obtain ⟨v,hv⟩ := originalCobleDVRActualEulerBranchValue_surjective K
    (originalCobleEulerThreePoleTarget K x y z)
  have hχ : originalCobleDVRActualEulerBranchValue K v = originalCobleEulerThreePoleTarget K x y z :=
    funext hv
  have hR : originalCobleActualABranchRationalCorrection K (originalCobleDVRActualEulerBranchValue K v) =
      originalCobleActualTranslatedEulerThreePoleRational K shift :=
    (congrArg (originalCobleActualABranchRationalCorrection K) hχ).trans
      (originalCobleActualTranslatedEulerThreePoleTarget_rational_read K shift x y z hN)
  refine ⟨v,fun i b₀ => ?_⟩
  obtain ⟨e,h⟩ := originalCobleDVRActualNormalizedDirectional_minus_correction_regular K v i b₀
  exact ⟨e,h.trans (congrArg (fun r => originalCobleDVRActualNormalizedDirectionalRational K v i-r) hR)⟩


/-- The translated family uses a separate actual ordered velocity roster. -/
def originalCobleDVRActualTranslatedEulerCechArc (shift : K) : Fin 10 → K × K :=
  Classical.choose (originalCobleDVRActual_sameTranslatedArc_threePole_germs K shift)

theorem originalCobleDVRActual_chosenTranslatedArc_threePole_germs (shift : K)
    (i : Fin 10) (b : Bool) :
    let j : ActualE0BranchIndex := (b,originalCobleFinTenOrder i)
    ∃ e : Localization.AtPrime (originalCobleActualABranchPrime K j).asIdeal,
      originalCobleActualABranchGermRational K j e =
        originalCobleDVRActualNormalizedDirectionalRational K
          (originalCobleDVRActualTranslatedEulerCechArc K shift) i -
            originalCobleActualTranslatedEulerThreePoleRational K shift :=
  (Classical.choose_spec (originalCobleDVRActual_sameTranslatedArc_threePole_germs K shift)) i b

end EPIPaperISexticProj.E0AlgebraicSpecialization
