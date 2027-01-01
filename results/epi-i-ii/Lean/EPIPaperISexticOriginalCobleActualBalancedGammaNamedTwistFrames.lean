import EPIPaperISexticOriginalCobleNormalizationOriginalProj
import EPIActualNativeSignedModelFactorOverlap

/-! The actual named O_Gamma(n) is the pullback of the literal binary twist along the original
strict-transform normalization isomorphism. Its two native signed coordinate frames are bases on
every actual smaller open. This does not compare them with the moving Euler rows of the selected
conormal. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualSignedProjPulledFrames EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev E := (originalCobleStrictTransformIsoSource K).hom
private abbrev k (b : Bool) : Fin 2 := if b then 0 else 1
private abbrev D (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i)
private abbrev hx (i : Fin 2) : MvPolynomial.X i∈grade K 1 := MvPolynomial.isHomogeneous_X K i

abbrev originalCobleActualBalancedGammaAxisOpen (b : Bool) : (G K).Opens :=
  (E K)⁻¹ᵁ D K (k b)

abbrev originalCobleActualBalancedGammaNamedLine (n : ℤ) : (G K).Modules :=
  (Scheme.Modules.pullback (E K)).obj (Proj.twistingSheaf (grade K) n)

def originalCobleActualBalancedGammaNamedAxisFrame (n : ℤ) (b : Bool) :
    let U := originalCobleActualBalancedGammaAxisOpen K b
    (SheafOfModules.unit U.toScheme.ringCatSheaf : U.toScheme.Modules) ≅
      (originalCobleActualBalancedGammaNamedLine K n).restrict U.ι :=
  nativeSignedModelFactorFrame (grade K) (E K) n (hx K (k b))
    (originalCobleActualBalancedGammaAxisOpen K b) le_rfl

def originalCobleActualBalancedGammaNamedAxisSection (n : ℤ) (b : Bool) :
    Γ(originalCobleActualBalancedGammaNamedLine K n,originalCobleActualBalancedGammaAxisOpen K b) :=
  ambientCompatibleFrameSection (originalCobleActualBalancedGammaNamedLine K n)
    (originalCobleActualBalancedGammaAxisOpen K b) (originalCobleActualBalancedGammaNamedAxisFrame K n b)

theorem original_Coble_actual_balanced_Gamma_named_axis_basis (n : ℤ) (b : Bool)
    (V : (G K).Opens) (h : V≤originalCobleActualBalancedGammaAxisOpen K b) :
    Function.Bijective (fun a : Γ(G K,V) =>
      a • (originalCobleActualBalancedGammaNamedLine K n).presheaf.map (homOfLE h).op
        (originalCobleActualBalancedGammaNamedAxisSection K n b)) :=
  ambientCompatibleFrameSection_bijective (originalCobleActualBalancedGammaNamedLine K n)
    (originalCobleActualBalancedGammaAxisOpen K b) (originalCobleActualBalancedGammaNamedAxisFrame K n b) V h

theorem original_Coble_actual_balanced_Gamma_axis_cover :
    (⨆ b : Bool,originalCobleActualBalancedGammaAxisOpen K b)=⊤ := by
  have h : (⨆ i : Fin 2,D K i)=⊤ :=
    Proj.iSup_basicOpen_eq_top (grade K) (MvPolynomial.X : Fin 2 → Poly K)
      (MvPolynomial.irrelevant_eq_span_X (Fin 2) K).le
  apply top_unique
  intro x _
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (h.ge (Opens.mem_top (E K x)))
  fin_cases i
  · exact Opens.mem_iSup.mpr ⟨true,(Scheme.Hom.mem_preimage (E K)).mpr hi⟩
  · exact Opens.mem_iSup.mpr ⟨false,(Scheme.Hom.mem_preimage (E K)).mpr hi⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
