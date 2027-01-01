import EPIPaperISexticActualAffineImageFinite
import EPIPaperISexticOriginalAFactorFraction
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Away.Basic

/-! Paper I §13.6, the original affine A arrow is an isomorphism on a
nonempty principal open. Only the ring arrow is asserted here. -/
noncomputable section

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

local instance originalADenseOpenSource_isDomain : IsDomain (SrcA K) :=
  Function.Injective.isDomain (literalRatPointSource K) (literalRatPointSource_injective K)

/-- Extend the clearing identity on a generating family to the same finite algebra. -/
private theorem clearFromSpanningFamily {R S ι : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (d : R) (v : ι → S)
    (hspan : let _ : Algebra R S := f.toAlgebra
      Submodule.span R (Set.range v) = ⊤)
    (hclear : ∀ i, ∃ a : R, f a = f d * v i) :
    ∀ b : S, ∃ a : R, f a = f d * b := by
  let _ : Algebra R S := f.toAlgebra
  let N : Submodule R S :=
    { carrier := {b | ∃ a : R, f a = f d * b}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro b b' ⟨a, ha⟩ ⟨a', ha'⟩
        refine ⟨a + a', ?_⟩
        rw [map_add, mul_add, ha, ha']
      smul_mem' := by
        rintro a b ⟨c, hc⟩
        refine ⟨a * c, ?_⟩
        have hsmul : a • b = f a * b := Algebra.smul_def a b
        calc
          f (a * c) = f a * f c := f.map_mul a c
          _ = f a * (f d * b) := congrArg (fun x : S => f a * x) hc
          _ = f d * (f a * b) := mul_left_comm _ _ _
          _ = f d * (a • b) := congrArg (fun x : S => f d * x) hsmul.symm }
  have hs : Submodule.span R (Set.range v) ≤ N := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact hclear i
  have htop : (⊤ : Submodule R S) ≤ N := by
    rw [← hspan]
    exact hs
  intro b
  exact htop (Submodule.mem_top : b ∈ (⊤ : Submodule R S))

/-- A single nonzero element of the real image quotient clears the whole
original source chart. It is not just a denominator for a generic vector. -/
theorem literalOriginalAActualFactor_commonDenominator [CharZero K] :
    ∃ d : AffineImageRing K, d ≠ 0 ∧
      ∀ b : SrcA K, ∃ a : AffineImageRing K,
        actualImageFactorRing K a = actualImageFactorRing K d * b := by
  let _ : Algebra (AffineImageRing K) (SrcA K) := (actualImageFactorRing K).toAlgebra
  let _ : Module.Finite (AffineImageRing K) (SrcA K) := actualImageFactorRing_finite K
  obtain ⟨n, v, hv⟩ :=
    Module.Finite.exists_fin (R := AffineImageRing K) (M := SrcA K)
  let φ : AffineImageField K →+* FractionRing (SrcA K) :=
    literalOriginalAActualFractionMap K
  let j : SrcA K →+* FractionRing (SrcA K) := algebraMap _ _
  have hsurj : Function.Surjective φ := (literalOriginalAActualFractionMap_bijective K).2
  let w (i : Fin n) : AffineImageField K := Classical.choose (hsurj (j (v i)))
  have hw (i : Fin n) : φ (w i) = j (v i) := Classical.choose_spec (hsurj (j (v i)))
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (AffineImageRing K)) w
  refine ⟨d, mem_nonZeroDivisors_iff_ne_zero.mp d.property,
    clearFromSpanningFamily (actualImageFactorRing K) d v hv ?_⟩
  intro i
  have hdi := hd i
  change ∃ a : AffineImageRing K, algebraMap (AffineImageRing K) (AffineImageField K) a =
    (d : AffineImageRing K) • w i at hdi
  obtain ⟨a, ha⟩ := hdi
  refine ⟨a, IsFractionRing.injective (SrcA K) (FractionRing (SrcA K)) ?_⟩
  change j (actualImageFactorRing K a) =
    j (actualImageFactorRing K (d : AffineImageRing K) * v i)
  have hmul : algebraMap (AffineImageRing K) (AffineImageField K) a =
      algebraMap (AffineImageRing K) (AffineImageField K) (d : AffineImageRing K) * w i :=
    ha.trans (Algebra.smul_def (R := AffineImageRing K) (A := AffineImageField K)
      (d : AffineImageRing K) (w i))
  have hread (x : AffineImageRing K) :
      φ (algebraMap (AffineImageRing K) (AffineImageField K) x) =
        j (actualImageFactorRing K x) :=
    literalOriginalAActualFractionMap_algebraMap K x
  calc
    j (actualImageFactorRing K a) = φ (algebraMap (AffineImageRing K) (AffineImageField K) a) :=
      (hread a).symm
    _ = φ (algebraMap (AffineImageRing K) (AffineImageField K) (d : AffineImageRing K) * w i) :=
      congrArg φ hmul
    _ = φ (algebraMap (AffineImageRing K) (AffineImageField K) (d : AffineImageRing K)) *
        φ (w i) := φ.map_mul _ _
    _ = j (actualImageFactorRing K (d : AffineImageRing K)) * j (v i) :=
      congrArg₂ (fun x y : FractionRing (SrcA K) => x * y) (hread d) (hw i)
    _ = j (actualImageFactorRing K (d : AffineImageRing K) * v i) := (j.map_mul _ _).symm

/-- The localization here is of the real map of the original A chart. -/
theorem literalOriginalAActualFactor_awayMap_bijective [CharZero K] :
    ∃ d : AffineImageRing K, d ≠ 0 ∧ actualImageFactorRing K d ≠ 0 ∧
      Function.Bijective (Localization.awayMap (actualImageFactorRing K) d) := by
  obtain ⟨d, hd, hclear⟩ := literalOriginalAActualFactor_commonDenominator K
  have hinj := actualImageFactorRing_injective K
  have hd' : actualImageFactorRing K d ≠ 0 :=
    fun h => hd (hinj (h.trans (map_zero (actualImageFactorRing K)).symm))
  refine ⟨d, hd, hd', ⟨Localization.awayMap_injective_iff.mpr ?_,
    Localization.awayMap_surjective_iff.mpr ?_⟩⟩
  · intro a ha
    have hzero : a = 0 := hinj (ha.trans (map_zero (actualImageFactorRing K)).symm)
    exact ⟨0, by rw [pow_zero, one_mul, hzero]⟩
  · intro b
    obtain ⟨a, ha⟩ := hclear b
    exact ⟨a, 1, by simpa only [pow_one] using ha⟩

end EPIPaperISexticProj
