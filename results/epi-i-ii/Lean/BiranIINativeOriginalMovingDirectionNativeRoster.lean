import BiranIINativeOriginalMovingDirectionRankOpen
import EPI.PlaneBlowupNative

/-! Same actual first-blowup native chart. Every finite family of frame
coefficients on this chart has compatible original weighted numerators
with one common Rees degree: pad by the actual pivot generator.
Consequently the checked moving-direction rank theorem applies to the
literal coefficient family of any fixed finite native chart roster,
with no prescribed polynomial numerator or initial weight hypothesis. -/
namespace BiranII.NativeOriginalMovingDirectionNativeRoster
open EPIOneMarkedRees EPI.Incidence.Coble.PlaneBlowup
open BiranII.NativeOriginalDirectionGlobalWeightedSection
open BiranII.NativeOriginalFirstDirectionStrictQuotient
open BiranII.NativeOriginalMovingDirectionTaylorDerivative
open BiranII.NativeOriginalMovingDirectionRankOpen
open scoped BigOperators Matrix
open Module LinearMap
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k]
variable {J : Type w} [Fintype J]

theorem actual_native_direction_chart_roster_common_numerator
    (p : k × k) (i : Fin 2) (y : J → NativeChart p i) :
    ∃ (ℓ : ℕ) (f : J → R k) (hOrder : ∀ j, f j ∈ markedIdeal p ^ ℓ),
      ∀ j, originalDirectionWeightedCoefficient p i ℓ (f j) (hOrder j) = y j ∧
        (EPI.Incidence.Coble.PlaneBlowup.polynomialChart p i).symm (y j) =
          strict p i ℓ (f j) := by
  classical
  have hn (j : J) := EPI.Incidence.Coble.PlaneBlowup.numerator p i (y j)
  choose m q hI hRad using hn
  let ℓ := Finset.univ.sup m
  have hle (j : J) : m j ≤ ℓ := Finset.le_sup (f := m) (Finset.mem_univ j)
  let f (j : J) := markedGenerator p i ^ (ℓ-m j) * q j
  have hOrder (j : J) : f j ∈ markedIdeal p ^ ℓ := by
    have hj := Ideal.mul_mem_mul
      (Ideal.pow_mem_pow (markedGenerator_mem p i) (ℓ-m j)) (hI j)
    rw [← pow_add,Nat.sub_add_cancel (hle j)] at hj
    exact hj
  refine ⟨ℓ,f,hOrder,fun j => ?_⟩
  have hPow : radial p i ^ ℓ = radial p i ^ (ℓ-m j) * radial p i ^ m j :=
    (congrArg (fun a : ℕ => radial p i ^ a) (Nat.sub_add_cancel (hle j)).symm).trans
      (pow_add (radial p i) (ℓ-m j) (m j))
  have hMap : nativeCoeff p i (f j) =
      radial p i ^ (ℓ-m j) * nativeCoeff p i (q j) :=
    (map_mul (nativeCoeff p i) (markedGenerator p i ^ (ℓ-m j)) (q j)).trans
      (congrArg (fun z : NativeChart p i => z * nativeCoeff p i (q j))
        (map_pow (nativeCoeff p i) (markedGenerator p i) (ℓ-m j)))
  have he : radial p i ^ ℓ * y j = nativeCoeff p i (f j) := by
    calc
      _ = (radial p i ^ (ℓ-m j) * radial p i ^ m j) * y j :=
        congrArg (fun z : NativeChart p i => z * y j) hPow
      _ = radial p i ^ (ℓ-m j) * (radial p i ^ m j * y j) :=
        @mul_assoc (NativeChart p i) (inferInstanceAs (Semigroup (NativeChart p i)))
          (radial p i ^ (ℓ-m j)) (radial p i ^ m j) (y j)
      _ = radial p i ^ (ℓ-m j) * nativeCoeff p i (q j) :=
        congrArg (fun z : NativeChart p i => radial p i ^ (ℓ-m j) * z) (hRad j)
      _ = _ := hMap.symm
  exact ⟨cancel p i ℓ
    ((actual_original_direction_weighted_coefficient_radial k p i ℓ (f j) (hOrder j)).trans he.symm),
    (local_equation i (hOrder j) (y j)).mp he⟩

/-- The same actual native chart frame, now using its coefficient rather
than an imposed plane polynomial numerator. -/
def nativeChartMovingDirectionMatrix
    (p : k × k) (i : Fin 2) (n : ℕ) (y : J → NativeChart p i) :
    Matrix (DirectionRowIndex n) J (Polynomial k) :=
  fun a j => slopeHasseRow
    ((EPI.Incidence.Coble.PlaneBlowup.polynomialChart p i).symm (y j))
    a.2.val a.2.rev.val

omit [Fintype J] in
theorem nativeChartMovingDirectionMatrix_eq
    (p : k × k) (i : Fin 2) (ℓ n : ℕ) (f : J → R k)
    (y : J → NativeChart p i)
    (h : ∀ j, (EPI.Incidence.Coble.PlaneBlowup.polynomialChart p i).symm (y j) =
      strict p i ℓ (f j)) :
    nativeChartMovingDirectionMatrix p i n y = nativeMovingDirectionMatrix p i ℓ n f := by
  ext a j
  simp only [nativeChartMovingDirectionMatrix,nativeMovingDirectionMatrix,h]

theorem actual_native_chart_moving_direction_point_kernel
    (p : k × k) (i : Fin 2) (n : ℕ) (y : J → NativeChart p i)
    (t : k) (x : J → k) :
    x ∈ ker ((nativeChartMovingDirectionMatrix p i n y).map
      (Polynomial.evalRingHom t)).mulVecLin ↔
    directionJetZero p i t n (∑ j, nativeCoeff p i (MvPolynomial.C (x j)) * y j) := by
  obtain ⟨ℓ,f,hOrder,hy⟩ := actual_native_direction_chart_roster_common_numerator p i y
  rw [nativeChartMovingDirectionMatrix_eq p i ℓ n f y (fun j => (hy j).2),
      actual_native_moving_direction_point_kernel p i ℓ n f hOrder t x]
  have h (j : J) := (hy j).1
  simp only [nativeMovingDirectionFamilyCoefficient,Polynomial.eval_C,h]

end
end BiranII.NativeOriginalMovingDirectionNativeRoster
