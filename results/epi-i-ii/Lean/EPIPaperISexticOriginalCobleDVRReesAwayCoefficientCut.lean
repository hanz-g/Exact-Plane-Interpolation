import EPIPaperISexticOriginalCobleDVRReesAwayCut
import EPIPaperISexticOriginalCobleDVRMarkedProjCut
import BiranIISurjectiveKernelSquare

/-! Public exact calculation from the strict original DVRReesCartesianCut. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperI.CriticalActualRelativeTenMarkCenter EPIOneMarkedRees
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open BiranII.SurjectiveKernelSquare
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

local notation "L" => Plane K
local notation "L₀" => MvPolynomial (Fin 2) K
local notation "J" => center (originalCobleDVRMarkedArc K v)
local notation "J₀" => OriginalCobleOldCoordinateCenter K
local notation "T" => reesAlgebra J
local notation "T₀" => reesAlgebra J₀
local notation "G" => reesAlgebra.grade J
local notation "G₀" => reesAlgebra.grade J₀
local notation "F" => originalCobleDVRMarkedReesGradedCut K v
local notation "aC" => originalCobleDVRReesAwayCoeff K v
local notation "aC₀" => originalCobleOldReesAwayCoeff K
local notation "ρ" => MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))

theorem originalCobleDVRReesAwayCoeff_actual_cut (s : T) {d : ℕ} (hs : s ∈ G d) :
    (Away.map F s).comp (aC s) = (aC₀ (F s)).comp ρ := by
  apply RingHom.ext
  intro a
  change Away.map F s (aC s a) = aC₀ (F s) (ρ a)
  have hs₀ : F s ∈ G₀ d := (F).map_mem hs
  have hC : F (algebraMap L T a) = algebraMap L₀ T₀ (ρ a) :=
    originalCobleDVRMarkedReesGradedCut_scalar K v a
  have hleft : Away.mk G hs 0 (algebraMap L T a)
      (by simpa only [zero_nsmul] using SetLike.algebraMap_mem_graded G a) = aC s a :=
    Away.mk_zero_eq_algebraMap (R := L) (𝒜 := G) hs a
  have hright : Away.mk G₀ hs₀ 0 (algebraMap L₀ T₀ (ρ a))
      (by simpa only [zero_nsmul] using SetLike.algebraMap_mem_graded G₀ (ρ a)) = aC₀ (F s) (ρ a) :=
    Away.mk_zero_eq_algebraMap (R := L₀) (𝒜 := G₀) hs₀ (ρ a)
  rw [← hleft, ← hright, Away.map_mk]
  apply val_injective (Submonoid.powers (F s))
  rw [Away.val_mk, Away.val_mk, hC]

end EPIPaperISexticProj.E0AlgebraicSpecialization
