import BiranIINativeOriginalFirstDirectionStrictQuotient
import BiranIISecondGraphNativeGlobalWeightedSection

/-! An actual homogeneous global section on the original one-mark Rees
over the affine plane has its fixed pivot-frame coefficient in precisely
the localization used for the chosen infinitely-near mark. Its true
thick-point quotient is therefore the strict equation's order at that
same slope. No abstract choice of a weighted coefficient is needed. -/
namespace BiranII.NativeOriginalDirectionGlobalWeightedSection
open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open EPIOneMarkedRees EPIOneMarkedRees.Overlap.Fractions EPI.Incidence.Coble.PlaneBlowup
open BiranII.SecondGraphNativeWeightedAwayEqualizer BiranII.SecondGraphNativeGlobalWeightedSection
open BiranII.NativeOriginalFirstDirectionMark BiranII.NativeOriginalFirstDirectionStrictQuotient
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def originalDirectionWeightedCoefficient {k : Type u} [Field k]
    (p : k × k) (i : Fin 2) (ℓ : ℕ) (f : EPIOneMarkedRees.R k) (hOrder : f ∈ markedIdeal p ^ ℓ) :
    NativeChart p i :=
  nativeWeightedAwayCoefficient (markedIdeal p) (markedGenerator_mem p i) ℓ ⟨f,hOrder⟩

theorem actual_original_direction_weighted_coefficient_radial
    (k : Type u) [Field k] (p : k × k) (i : Fin 2) (ℓ : ℕ)
    (f : EPIOneMarkedRees.R k) (hOrder : f ∈ markedIdeal p ^ ℓ) :
    radial p i ^ ℓ * originalDirectionWeightedCoefficient p i ℓ f hOrder = nativeCoeff p i f := by
  let F : reesAlgebra (markedIdeal p) :=
    ⟨Polynomial.monomial ℓ f, reesAlgebra.monomial_mem.mpr hOrder⟩
  have hF : F ∈ actualGrading p (ℓ • (1 : ℕ)) := by
    simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using reesAlgebra.monomial_mem_grade hOrder
  have h := chartFrac_mk_cleared p i ℓ F hF
  have hCoeff : (F : Polynomial (EPIOneMarkedRees.R k)).coeff ℓ = f :=
    Polynomial.coeff_monomial_same ℓ f
  rw [hCoeff] at h
  apply chartFrac_injective
  rw [map_mul]
  let y : NativeChart p i := originalDirectionWeightedCoefficient p i ℓ f hOrder
  change chartFrac p i (radial p i ^ ℓ) * chartFrac p i y = chartFrac p i (nativeCoeff p i f)
  have hRad : chartFrac p i (radial p i ^ ℓ) = baseCoeff k (markedGenerator p i) ^ ℓ :=
    (map_pow (chartFrac p i) (radial p i) ℓ).trans
      (congrArg (· ^ ℓ) (chartFrac_nativeCoeff p i (markedGenerator p i)))
  calc
    _ = baseCoeff k (markedGenerator p i) ^ ℓ * chartFrac p i y :=
      congrArg (· * chartFrac p i y) hRad
    _ = chartFrac p i y * baseCoeff k (markedGenerator p i) ^ ℓ := mul_comm _ _
    _ = baseCoeff k f := h
    _ = _ := (chartFrac_nativeCoeff p i f).symm

theorem actual_original_direction_global_section_on_same_pivot
    (k : Type u) [Field k] (p : k × k) (i : Fin 2) (ℓ : ℕ)
    (f : EPIOneMarkedRees.R k) (hOrder : f ∈ markedIdeal p ^ ℓ) :
    let G := actualGrading p
    let a := degreeOne p i
    let ha := degreeOne_mem p i
    let U := Proj.basicOpen G a
    (Proj.twistingSheaf G (ℓ : ℤ)).presheaf.map U.leTop.op
        (nativeGraphGlobalWeightedSection (markedIdeal p) ℓ ⟨f,hOrder⟩) =
      (Proj.awayToSection G a (originalDirectionWeightedCoefficient p i ℓ f hOrder)) •
        Proj.twistingSheaf.epiThinChartGenerator (ℓ : ℤ) a ha U le_rfl :=
  native_graph_global_weighted_section_on_same_pivot (markedIdeal p) (markedGenerator_mem p i) ℓ ⟨f,hOrder⟩

theorem actual_original_direction_global_section_strict_jet
    (k : Type u) [Field k] (p : k × k) (i : Fin 2) (t : k) (ℓ n : ℕ)
    (f : EPIOneMarkedRees.R k) (hOrder : f ∈ markedIdeal p ^ ℓ) :
    directionJetZero p i t n (originalDirectionWeightedCoefficient p i ℓ f hOrder) ↔
      strict p i ℓ f ∈ markedIdeal (0,t)^n :=
  (actual_original_first_direction_strict_quotient k p i t ℓ n f hOrder).2
    (originalDirectionWeightedCoefficient p i ℓ f hOrder)
    (actual_original_direction_weighted_coefficient_radial k p i ℓ f hOrder)

end
end BiranII.NativeOriginalDirectionGlobalWeightedSection
