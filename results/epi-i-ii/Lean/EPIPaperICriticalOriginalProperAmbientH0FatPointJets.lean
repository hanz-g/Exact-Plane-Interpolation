import EPIPaperICriticalOriginalProjectiveGlobalForms
import EPIPaperICriticalOriginalProjectiveGlobalFormsInjective
import EPIPaperICriticalProjectiveFormsFatPointJets

/-! Jet evaluation of every section of the actual ambient projective
twisting sheaf on the same marked fat-point quotients. This is proper
ambient plane H⁰; it is not a comparison of arbitrary upstairs H⁰ on
a proper blowup. -/
namespace EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open AlgebraicGeometry MvPolynomial BiranII EPIOneMarkedRees EPI.PolynomialJet
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open EPIPaperI.CriticalOriginalProjectiveGlobalForms
open EPIPaperI.CriticalOriginalProjectiveGlobalFormsInjective
open scoped AlgebraicGeometry

noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra

universe u v
variable (R : Type u) [CommRing R]

abbrev AmbientTop (D : ℕ) := Γ(Proj.twistingSheaf (planeGrading R) (D : ℤ), ⊤)

def originalAmbientFormsEquiv (D : ℕ) : (planeGrading R D) ≃+ AmbientTop R D :=
  AddEquiv.ofBijective (Proj.toTwistingSheaf (planeGrading R) (rfl : (D : ℤ) = D) ⊤)
    ⟨original_projective_twisting_section_injective R D,
      original_projective_twisting_section_surjective R D⟩

variable {K : Type u} [Field K] {ι : Type v}

def originalAmbientSectionOfJetCoefficients (D : ℕ) : Lower K (D + 1) ≃+ AmbientTop K D :=
  (formsOfJetCoefficients D).toAddEquiv.trans (originalAmbientFormsEquiv K D)

def originalAmbientFatPointValues (n : ι → ℕ) (p : ι → K × K) (D : ℕ) :
    AmbientTop K D →+ LocalValues n p :=
  (originalFatPointValues n p D).toAddMonoidHom.comp (originalAmbientFormsEquiv K D).symm.toAddMonoidHom

def originalAmbientJet (n : ι → ℕ) (p : ι → K × K) (D : ℕ) :
    AmbientTop K D →+ Targets K n :=
  (localJet n p).toLinearMap.toAddMonoidHom.comp (originalAmbientFatPointValues n p D)

theorem original_ambient_fat_point_class (n : ι → ℕ) (p : ι → K × K) (D : ℕ)
    (s : AmbientTop K D) (i : ι) :
    originalAmbientFatPointValues n p D s i =
      Ideal.Quotient.mk (markedIdeal (p i) ^ n i)
        (TauCeti.dehomogenize (R := K) (0 : Fin 3) ((originalAmbientFormsEquiv K D).symm s).val) :=
  originalFatPointValues_literal n p D ((originalAmbientFormsEquiv K D).symm s) i

theorem original_ambient_global_jet_square (n : ι → ℕ) (p : ι → K × K) (D : ℕ)
    (c : Lower K (D + 1)) :
    originalAmbientJet n p D (originalAmbientSectionOfJetCoefficients D c) =
      BiranII.atSites n p (D + 1) c := by
  change localJet n p (originalFatPointValues n p D
    ((originalAmbientFormsEquiv K D).symm ((originalAmbientFormsEquiv K D)
      (formsOfJetCoefficients D c)))) = _
  rw [(originalAmbientFormsEquiv K D).symm_apply_apply]
  exact original_fat_point_jet_square n p D c

theorem original_ambient_jet_zero_iff_all_mark_classes_zero
    (n : ι → ℕ) (p : ι → K × K) (D : ℕ) (s : AmbientTop K D) :
    originalAmbientJet n p D s = 0 ↔ ∀ i,
      Ideal.Quotient.mk (markedIdeal (p i) ^ n i)
        (TauCeti.dehomogenize (R := K) (0 : Fin 3) ((originalAmbientFormsEquiv K D).symm s).val) = 0 := by
  change localJet n p (originalAmbientFatPointValues n p D s) = 0 ↔ _
  constructor
  · intro h i
    have hz : originalAmbientFatPointValues n p D s = 0 :=
      (localJet n p).injective (h.trans (map_zero _).symm)
    exact (original_ambient_fat_point_class n p D s i).symm.trans (congrFun hz i)
  · intro h
    have hz : originalAmbientFatPointValues n p D s = 0 := by
      funext i
      exact (original_ambient_fat_point_class n p D s i).trans (h i)
    rw [hz, map_zero]

end
end EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
