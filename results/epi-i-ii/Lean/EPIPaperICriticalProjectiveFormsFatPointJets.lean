import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import EPI.JetQuotient

/-! Same fixed-degree homogeneous forms, fixed affine chart and ordered
marked fat-point quotients. No assertion of generic rank or of extension
of arbitrary upstairs sections outside the displayed standard chart. -/
namespace EPIPaperI.CriticalProjectiveFormsFatPointJets
open MvPolynomial BiranII EPIOneMarkedRees EPI.PolynomialJet

noncomputable section
set_option autoImplicit false

universe u v
variable (R : Type u) [CommRing R]

abbrev PlaneForms (D : ℕ) := homogeneousSubmodule (Fin 3) R D
abbrev BoundedPlane (D : ℕ) := restrictTotalDegree (Fin 2) R D

def boundedDehom (D : ℕ) : PlaneForms R D →ₗ[R] BoundedPlane R D :=
  LinearMap.codRestrict (BoundedPlane R D)
    ((TauCeti.dehomogenize (R := R) (0 : Fin 3)).toLinearMap.comp
      (homogeneousSubmodule (Fin 3) R D).subtype)
    (fun F ↦ (mem_restrictTotalDegree (Fin 2) D _).mpr
      ((TauCeti.totalDegree_dehomogenize_le (0 : Fin 3) F.val).trans
        ((mem_homogeneousSubmodule _ _).mp F.property).totalDegree_le))

theorem boundedDehom_bijective (D : ℕ) : Function.Bijective (boundedDehom R D) := by
  constructor
  · intro F G e
    apply Subtype.ext
    exact TauCeti.dehomogenize_injOn (R := R) (0 : Fin 3) D
      ((mem_homogeneousSubmodule _ _).mp F.property)
      ((mem_homogeneousSubmodule _ _).mp G.property)
      (congrArg (fun x : BoundedPlane R D ↦ x.val) e)
  · intro P
    obtain ⟨F, hF, h⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq
      (0 : Fin 3) ((mem_restrictTotalDegree (Fin 2) D P.val).mp P.property)
    exact ⟨⟨F, (mem_homogeneousSubmodule _ _).mpr hF⟩, Subtype.ext h⟩

def homogeneousChartEquiv (D : ℕ) : PlaneForms R D ≃ₗ[R] BoundedPlane R D :=
  LinearEquiv.ofBijective (boundedDehom R D) (boundedDehom_bijective R D)

theorem homogeneousChartEquiv_literal (D : ℕ) (F : PlaneForms R D) :
    (homogeneousChartEquiv R D F).val =
      TauCeti.dehomogenize (R := R) (0 : Fin 3) F.val := rfl

variable {K : Type u} [Field K] {ι : Type v}

def formsOfJetCoefficients (D : ℕ) : Lower K (D + 1) ≃ₗ[K] PlaneForms K D :=
  (bounded K D).trans (homogeneousChartEquiv K D).symm

def originalFatPointValues (n : ι → ℕ) (p : ι → K × K) (D : ℕ) :
    PlaneForms K D →ₗ[K] LocalValues n p :=
  (restrict n p D).comp (boundedDehom K D)

theorem originalFatPointValues_literal (n : ι → ℕ) (p : ι → K × K) (D : ℕ)
    (F : PlaneForms K D) (i : ι) :
    originalFatPointValues n p D F i =
      Ideal.Quotient.mk (markedIdeal (p i) ^ n i)
        (TauCeti.dehomogenize (R := K) (0 : Fin 3) F.val) := rfl

theorem original_fat_point_jet_square (n : ι → ℕ) (p : ι → K × K) (D : ℕ)
    (c : Lower K (D + 1)) :
    localJet n p (originalFatPointValues n p D (formsOfJetCoefficients D c)) =
      BiranII.atSites n p (D + 1) c := by
  have hc : boundedDehom K D (formsOfJetCoefficients D c) = bounded K D c :=
    (homogeneousChartEquiv K D).apply_symm_apply (bounded K D c)
  change localJet n p (restrict n p D (boundedDehom K D (formsOfJetCoefficients D c))) = _
  rw [hc]
  exact restriction_jet n p D c

theorem original_fat_point_zero_iff_atSites (n : ι → ℕ) (p : ι → K × K) (D : ℕ)
    (c : Lower K (D + 1)) :
    originalFatPointValues n p D (formsOfJetCoefficients D c) = 0 ↔
      BiranII.atSites n p (D + 1) c = 0 := by
  rw [← original_fat_point_jet_square n p D c]
  exact ⟨fun h ↦ h ▸ map_zero _, fun h ↦ (localJet n p).injective (h.trans (map_zero _).symm)⟩

end
end EPIPaperI.CriticalProjectiveFormsFatPointJets
