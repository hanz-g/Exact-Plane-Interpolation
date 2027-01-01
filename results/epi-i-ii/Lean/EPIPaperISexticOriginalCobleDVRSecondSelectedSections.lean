import EPIPaperISexticOriginalCobleDVRSelectedReesOpening
import EPIPaperISexticOriginalCobleDVRSecondCenterAffinePair
import EPIPaperISexticOriginalCobleDVRRecoveredSelectedSections
import EPIPaperISexticOriginalCobleOldSeparatorRange
import EPIPaperISexticOriginalCobleOldLeftBaseCut

/-! Specialized section and coefficient maps on the original selected affine
U. The old preimage is the actual earlier Cartier separator open. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization BiranII
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane center)
open EPIOneMarkedRees
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] recoveredCobleDVRFirstLeft_openImmersion
attribute [local instance] originalCobleOldLeftEmbedding_isOpenImmersion
attribute [local instance] originalCobleOldReesAffineToGlued_isOpenImmersion

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
local notation "DvrCoefficients" => PowerSeries K
local notation "J" => center (originalCobleDVRMarkedArc K v)
local notation "J₀" => OriginalCobleOldCoordinateCenter K
local notation "G" => reesAlgebra.grade J
local notation "G₀" => reesAlgebra.grade J₀
local notation "Y" => originalCobleDVRFirstGlued K v
local notation "j" => originalCobleDVRFirstLeft K v
local notation "j₀" => originalCobleOldLeftEmbedding K
local notation "g" => originalCobleDVROldToFirst K v
local notation "ρ" => MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))
local notation "d" t:arg s:arg => originalCobleDVRSelectedReesDenominator K v t s

/-- Compatibility name for the regular pair. -/
theorem originalCobleDVRSelectedFirstLeft_openImmersion : IsOpenImmersion j :=
  recoveredCobleDVRFirstLeft_openImmersion K v

/-- This is the actual affine image under the real left open immersion. -/
def originalCobleDVRSelectedGluedAffineOpen (t : actualReesIndex J) (s : Plane K) : (Y).affineOpens :=
  ⟨j ''ᵁ Proj.basicOpen G (d t s),
    (Proj.isAffineOpen_basicOpen G (d t s)
      (originalCobleDVRSelectedReesDenominator_degree K v t s) Nat.zero_lt_one).image_of_isOpenImmersion j⟩

def originalCobleDVRSelectedSectionsEquiv
    (t : actualReesIndex J) (s : Plane K) (U : (Y).affineOpens)
    (hU : U.val = j ''ᵁ Proj.basicOpen G (d t s)) :
    Γ(Y,U.val) ≃+* HomogeneousLocalization.Away G (d t s) :=
  recoveredCobleDVRNativeSelectedSectionsEquiv K v (d t s)
    (originalCobleDVRSelectedReesDenominator_degree K v t s) U hU

theorem originalCobleDVRSelectedSections_coeff
    (t : actualReesIndex J) (s : Plane K) (U : (Y).affineOpens)
    (hU : U.val = j ''ᵁ Proj.basicOpen G (d t s)) (r : DvrCoefficients) :
    originalCobleDVRSelectedSectionsEquiv K v t s U hU
      (originalCobleDVRSecondAffineCoeff K v U r) =
        originalCobleDVRSelectedChartCoeff K v t s r :=
  recoveredCobleDVRNativeSelectedSections_coeff K v (d t s)
    (originalCobleDVRSelectedReesDenominator_degree K v t s) U hU r

theorem originalCobleDVRSelectedSections_tau
    (t : actualReesIndex J) (s : Plane K) (U : (Y).affineOpens)
    (hU : U.val = j ''ᵁ Proj.basicOpen G (d t s)) :
    originalCobleDVRSelectedSectionsEquiv K v t s U hU (originalCobleDVRSecondAffineTau K v U) =
      originalCobleDVRSelectedChartCoeff K v t s (PowerSeries.X : DvrCoefficients) :=
  originalCobleDVRSelectedSections_coeff K v t s U hU (PowerSeries.X : DvrCoefficients)

private theorem dvrOldSelectedOpening_image
    (t₀ : actualReesIndex J₀) (s₀ : Poly₂ K) :
    j₀ ''ᵁ Proj.basicOpen G₀
        (algebraMap (Poly₂ K) (reesAlgebra J₀) s₀ * actualReesMonomial J₀ t₀) =
      (originalCobleOldSeparatorAffineOpen K t₀ s₀).val := by
  let π := actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)
  let a := originalCobleOldReesAffineToLeft K t₀
  let c := originalCobleOldReesAffineToGlued K t₀
  let B := OriginalCobleOldReesChartRing K t₀
  let Q := (originalCobleOldSeparatorAffineOpen K t₀ s₀).val
  let V := Proj.basicOpen G₀
    (algebraMap (Poly₂ K) (reesAlgebra J₀) s₀ * actualReesMonomial J₀ t₀)
  let f : Poly₂ K →+* B := algebraMap _ _
  let _ : IsOpenImmersion a := by
    change IsOpenImmersion (Proj.awayι G₀ (actualReesMonomial J₀ t₀)
      (reesAlgebra.monomialDegreeOne_mem_grade t₀.property.1) Nat.zero_lt_one)
    infer_instance
  have ha : a.opensRange = Proj.basicOpen G₀ (actualReesMonomial J₀ t₀) :=
    Proj.opensRange_awayι G₀ (actualReesMonomial J₀ t₀)
      (reesAlgebra.monomialDegreeOne_mem_grade t₀.property.1) Nat.zero_lt_one
  have hp : a ≫ π = Spec.map (CommRingCat.ofHom f) :=
    reesActualChart_awayι_projToBaseSpec J₀ t₀
  have hV : V = (π ⁻¹ᵁ PrimeSpectrum.basicOpen s₀) ⊓ a.opensRange := by
    change Proj.basicOpen G₀ (_ * _) = _
    rw [Proj.basicOpen_mul, ← originalCobleOldLeft_proj_baseCut K s₀, ← ha]
  have hp' : (a ≫ π) ⁻¹ᵁ PrimeSpectrum.basicOpen s₀ =
      PrimeSpectrum.basicOpen (f s₀) :=
    (congrArg (fun k => k ⁻¹ᵁ PrimeSpectrum.basicOpen s₀) hp).trans
      (SpecMap_preimage_basicOpen (CommRingCat.ofHom f) s₀)
  have hpre : a ⁻¹ᵁ V = PrimeSpectrum.basicOpen (f s₀) := by
    rw [hV, Scheme.Hom.preimage_inf, Scheme.Hom.preimage_opensRange, inf_top_eq]
    exact (Scheme.Hom.comp_preimage a π (PrimeSpectrum.basicOpen s₀)).symm.trans hp'
  have himage : a ''ᵁ PrimeSpectrum.basicOpen (f s₀) = V := by
    calc
      _ = a ''ᵁ (a ⁻¹ᵁ V) := congrArg (fun x => a ''ᵁ x) hpre.symm
      _ = a.opensRange ⊓ V := a.image_preimage_eq_opensRange_inf V
      _ = _ := inf_eq_right.mpr (by rw [hV]; exact inf_le_right)
  have hc : c ⁻¹ᵁ Q = PrimeSpectrum.basicOpen (f s₀) :=
    originalCobleOldSeparatorAffineOpen_preimage K t₀ s₀
  have hQ : Q ≤ c.opensRange := by
    have hQ' : Q ≤ (originalCobleOldReesAffineOpen K t₀).val :=
      (OriginalCobleGluedOldArm K).basicOpen_le (originalCobleOldSeparatorSection K t₀ s₀)
    exact hQ'.trans c.image_top_eq_opensRange.le
  change j₀ ''ᵁ V = Q
  calc
    _ = j₀ ''ᵁ (a ''ᵁ PrimeSpectrum.basicOpen (f s₀)) := congrArg (fun x => j₀ ''ᵁ x) himage.symm
    _ = (a ≫ j₀) ''ᵁ PrimeSpectrum.basicOpen (f s₀) :=
      (Scheme.Hom.comp_image a j₀ _).symm
    _ = c ''ᵁ (c ⁻¹ᵁ Q) := congrArg (fun x => c ''ᵁ x) hc.symm
    _ = c.opensRange ⊓ Q := c.image_preimage_eq_opensRange_inf Q
    _ = _ := inf_eq_right.mpr hQ

theorem originalCobleDVRSelectedGluedAffineOpen_old_preimage
    (t : actualReesIndex J) (s : Plane K) (t₀ : actualReesIndex J₀) (s₀ : Poly₂ K)
    (ht : ρ t.val = t₀.val) (hs : ρ s = s₀) :
    (g) ⁻¹ᵁ (originalCobleDVRSelectedGluedAffineOpen K v t s).val =
      (originalCobleOldSeparatorAffineOpen K t₀ s₀).val := by
  let Cut := originalCobleDVRMarkedProjCut K v
  let W := Proj.basicOpen G (d t s)
  let F := originalCobleDVRMarkedReesGradedCut K v
  have hCut : Cut ⁻¹ᵁ W = Proj.basicOpen G₀ (F (d t s)) := by
    change (originalCobleDVRMarkedProjCut K v) ⁻¹ᵁ Proj.basicOpen G (d t s) = _
    unfold originalCobleDVRMarkedProjCut
    exact Proj.map_preimage_basicOpen _ _ _
  have hPB : IsPullback Cut j₀ j g := originalCobleDVROldToFirst_left_chart K v
  have hIm : j₀ ''ᵁ (Cut ⁻¹ᵁ W) = g ⁻¹ᵁ (j ''ᵁ W) :=
    IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback hPB W
  have hD := originalCobleDVRSelectedReesDenominator_cut K v t s t₀ s₀ ht hs
  change g ⁻¹ᵁ (j ''ᵁ W) = _
  exact hIm.symm.trans ((congrArg
    (fun O : (OriginalCobleOldLeftReesArm K).Opens => j₀ ''ᵁ O)
      (hCut.trans (congrArg (Proj.basicOpen G₀) hD))).trans (dvrOldSelectedOpening_image K t₀ s₀))

/-- Same separator, both specified old directions, actual old central
preimage, and the physical τ on the very same relative affine open. -/
theorem originalCobleDVRSelectedGluedTwoOpen_coeff_readback
    (i : Fin 10) (t₀ : Fin 2 → actualReesIndex J₀) (s₀ : Poly₂ K) (hs₀ : s₀ ≠ 0)
    (ht₀ : ∀ b : Fin 2, (t₀ b).val = s₀ * markedGenerator (originalCobleAffineOrderedMark K i) b) :
    ∃ s : Plane K, ρ s = s₀ ∧ s ≠ 0 ∧ ∃ t : Fin 2 → actualReesIndex J,
      ∀ b : Fin 2, ρ (t b).val = s₀ * markedGenerator (originalCobleAffineOrderedMark K i) b ∧
        ∃ U : (Y).affineOpens, ∃ hU : U.val = j ''ᵁ Proj.basicOpen G (d (t b) s),
          g ⁻¹ᵁ U.val = (originalCobleOldSeparatorAffineOpen K (t₀ b) s₀).val ∧
          originalCobleDVRSelectedSectionsEquiv K v (t b) s U hU
              (originalCobleDVRSecondAffineTau K v U) =
            originalCobleDVRSelectedChartCoeff K v (t b) s (PowerSeries.X : DvrCoefficients) := by
  obtain ⟨s,hs,hn,t,ht⟩ := originalCobleDVRSelectedTwoDenominators_lift K v t₀ s₀ hs₀
  refine ⟨s,hs,hn,t,fun b => ⟨(ht b).1.trans (ht₀ b), ?_⟩⟩
  let U := originalCobleDVRSelectedGluedAffineOpen K v (t b) s
  have hU : U.val = j ''ᵁ Proj.basicOpen G (d (t b) s) := rfl
  exact ⟨U,hU,originalCobleDVRSelectedGluedAffineOpen_old_preimage K v (t b) s
    (t₀ b) s₀ (ht b).1 hs, originalCobleDVRSelectedSections_tau K v (t b) s U hU⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
