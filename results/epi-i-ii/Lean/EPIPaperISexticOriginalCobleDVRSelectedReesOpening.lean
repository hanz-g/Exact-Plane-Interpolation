import EPIPaperISexticOriginalCobleDVRReesAwayCut

/-! Reconstructed selected denominators, built from the actual original
old indices and one separator lift, not from a replacement mark or chart. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII HomogeneousLocalization
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane center)
open EPIOneMarkedRees
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
local notation "R" => PowerSeries K
local notation "A" => Plane K
local notation "J" => center (originalCobleDVRMarkedArc K v)
local notation "J₀" => OriginalCobleOldCoordinateCenter K
local notation "T" => reesAlgebra J
local notation "T₀" => reesAlgebra J₀
local notation "G" => reesAlgebra.grade J
private abbrev selectedReduction : Plane K →+* Poly₂ K :=
  MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff : PowerSeries K →+* K)

def originalCobleDVRSelectedReesDenominator (t : actualReesIndex J) (s : A) : T :=
  algebraMap A T s * actualReesMonomial J t

theorem originalCobleDVRSelectedReesDenominator_degree (t : actualReesIndex J) (s : A) :
    originalCobleDVRSelectedReesDenominator K v t s ∈ G 1 := by
  have h : algebraMap A T s ∈ G 0 := SetLike.algebraMap_mem_graded G s
  have ht : actualReesMonomial J t ∈ G 1 := reesAlgebra.monomialDegreeOne_mem_grade t.property.1
  change algebraMap A T s * actualReesMonomial J t ∈ G 1
  simpa only [zero_add] using SetLike.mul_mem_graded h ht

theorem originalCobleDVRSelectedReesDenominator_cut (t : actualReesIndex J) (s : A)
    (t₀ : actualReesIndex J₀) (s₀ : Poly₂ K) (ht : (selectedReduction K) t.val = t₀.val) (hs : (selectedReduction K) s = s₀) :
    originalCobleDVRMarkedReesGradedCut K v (originalCobleDVRSelectedReesDenominator K v t s) =
      algebraMap (Poly₂ K) T₀ s₀ * actualReesMonomial J₀ t₀ := by
  let F := originalCobleDVRMarkedReesGradedCut K v
  have hm : F (actualReesMonomial J t) = actualReesMonomial J₀ t₀ := by
    apply Subtype.ext
    change Polynomial.map (selectedReduction K) (Polynomial.monomial 1 t.val) = Polynomial.monomial 1 t₀.val
    exact (Polynomial.map_monomial (selectedReduction K)).trans (congrArg (Polynomial.monomial 1) ht)
  have hc : F (algebraMap A T s) = algebraMap (Poly₂ K) T₀ s₀ :=
    (originalCobleDVRMarkedReesGradedCut_scalar K v s).trans
      (congrArg (algebraMap (Poly₂ K) T₀) hs)
  change F (algebraMap A T s * actualReesMonomial J t) = _
  rw [map_mul, hc, hm]

omit [CharZero K] [IsAlgClosed K] in
private theorem selectedOriginalDVRPolyReduction_surjective :
    Function.Surjective ((selectedReduction K) : A →+* Poly₂ K) :=
  MvPolynomial.map_surjective (σ := Fin 2) (PowerSeries.constantCoeff : R →+* K)
    PowerSeries.constantCoeff_surj

theorem originalCobleDVRSelectedIndex_lift (t₀ : actualReesIndex J₀) :
    ∃ t : actualReesIndex J, (selectedReduction K) t.val = t₀.val := by
  have h₀ : t₀.val ∈ J₀ ^ 1 := by simpa only [pow_one] using t₀.property.1
  rw [← originalCobleDVRMarkedCenter_pow_specializes K v 1] at h₀
  obtain ⟨a,ha,hc⟩ := (Ideal.mem_map_iff_of_surjective (selectedReduction K)
    (selectedOriginalDVRPolyReduction_surjective K)).mp h₀
  have hmem : a ∈ J := by simpa only [pow_one] using ha
  have hne : a ≠ 0 := fun z => t₀.property.2
    (hc.symm.trans ((congrArg (selectedReduction K) z).trans (map_zero (selectedReduction K))))
  exact ⟨⟨a,hmem,hne⟩,hc⟩

/-- Both original radial indices lift while the original separator has one
common lift. No radial axis or point of the old ordered roster is replaced. -/
theorem originalCobleDVRSelectedTwoDenominators_lift
    (t₀ : Fin 2 → actualReesIndex J₀) (s₀ : Poly₂ K) (hs₀ : s₀ ≠ 0) :
    ∃ s : A, (selectedReduction K) s = s₀ ∧ s ≠ 0 ∧ ∃ t : Fin 2 → actualReesIndex J,
      ∀ b : Fin 2, (selectedReduction K) (t b).val = (t₀ b).val ∧
        originalCobleDVRMarkedReesGradedCut K v
          (originalCobleDVRSelectedReesDenominator K v (t b) s) =
            algebraMap (Poly₂ K) T₀ s₀ * actualReesMonomial J₀ (t₀ b) := by
  classical
  have hsLift : ∃ a : A, (selectedReduction K) a = s₀ :=
    selectedOriginalDVRPolyReduction_surjective K s₀
  obtain ⟨s,hs⟩ := hsLift
  have hn : s ≠ 0 := fun hz => hs₀ (hs.symm.trans ((congrArg (selectedReduction K) hz).trans (map_zero (selectedReduction K))))
  choose t ht using fun b : Fin 2 => originalCobleDVRSelectedIndex_lift K v (t₀ b)
  exact ⟨s,hs,hn,t,fun b => ⟨ht b,
    originalCobleDVRSelectedReesDenominator_cut K v (t b) s (t₀ b) s₀ (ht b) hs⟩⟩

def originalCobleDVRSelectedChartCoeff (t : actualReesIndex J) (s : A) :
    R →+* HomogeneousLocalization.Away G (originalCobleDVRSelectedReesDenominator K v t s) :=
  (originalCobleDVRReesAwayCoeff K v (originalCobleDVRSelectedReesDenominator K v t s)).comp
    (MvPolynomial.C : R →+* A)

theorem originalCobleDVRSelectedChartCoeff_apply (t : actualReesIndex J) (s : A) (r : R) :
    originalCobleDVRSelectedChartCoeff K v t s r =
      originalCobleDVRReesAwayCoeff K v (originalCobleDVRSelectedReesDenominator K v t s)
        (MvPolynomial.C r) := rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
