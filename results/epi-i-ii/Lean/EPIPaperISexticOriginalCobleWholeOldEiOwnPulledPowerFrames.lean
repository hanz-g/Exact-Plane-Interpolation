import EPIPaperISexticOriginalCobleWholeOldEiNativeLaurentRadiusCoefficient
import EPIPaperISexticOriginalCobleOldMarkedFibreChosenSeparatorWitness
import EPIPaperISexticOriginalCobleIndividualExceptionalOwnCutRadiusPowers
import EPIActualNativePulledPowerIdealGeneratorTransition
import EPIActualNativePulledIdealGeneratorFrameBasis

/-! Read the genuine individual ideal-module power restricted to the
whole original marked old exceptional fibre. Local basis sections
come from the same original regular radius in its own separator;
transition is the literal Laurent X^r read, even though the image
of the original ideal on its own closed fibre is zero. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace BiranII EPIOneMarkedRees
open EPIPaperI.ActualPlaneChartZero EPI.CobleReesSeparatorCut
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees
open EPI.ActualBinaryPolynomialOpenLaurent EPI.ActualNativePullbackSections
open EPI.ActualIdealRegularFrame EPI.ActualIdealPowerNativeTransition
open EPI.ActualNativePulledIdealGeneratorFrameBasis EPI.ActualNativePulledPowerIdealGeneratorTransition
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev J := OriginalCobleOldCoordinateCenter K
private abbrev p (i : Fin 10) := Limits.pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev I (i : Fin 10) := originalCobleOldIndividualExceptionalIdeal K i
private abbrev M (i : Fin 10) (r : ℕ) : (E K i).Modules := (Scheme.Modules.pullback (p K i)).obj ((I K i)^r).sheaf
private abbrev U (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) (b : Fin 2) :=
  originalCobleWholeOldEiActualSeparatorPreimage K i C b
private abbrev W (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) (b : Fin 2) :=
  originalCobleOldSeparatorAffineOpen K (C.index b) C.sep
private abbrev B (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) (b : Fin 2) :=
  CommRingCat.of (Cut (J K) (C.index b) C.sep)
private abbrev a (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) (b : Fin 2) :=
  originalCobleOldActualSeparatorLeftArrow K (C.index b) C.sep ≫ originalCobleOldLeftEmbedding K

structure ActualOriginalOldEiOwnPulledPowerFrames (i : Fin 10) (r : ℕ) where
  C : ActualOldMarkedFibrePolynomialCover K i
  basisSection : ∀ b : Fin 2, Γ(M K i r,U K i C b)
  basis : ∀ (b : Fin 2) (V : (E K i).Opens) (hV : V ≤ U K i C b),
    Function.Surjective (fun c : Γ(E K i,V) =>
      c • (M K i r).presheaf.map (homOfLE hV).op (basisSection b))
  ratio : Γ(E K i,U K i C 0 ⊓ U K i C 1)
  transition :
    (M K i r).presheaf.map (homOfLE (inf_le_right : U K i C 0 ⊓ U K i C 1 ≤ U K i C 1)).op (basisSection 1) =
      ratio • (M K i r).presheaf.map (homOfLE (inf_le_left : U K i C 0 ⊓ U K i C 1 ≤ U K i C 0)).op (basisSection 0)
  ratioRead : originalCobleWholeOldEiNativeLaurentRead K i C ratio =
    (algebraMap (Polynomial K) (standardBinaryLaurentRing K) Polynomial.X)^r

theorem original_coble_whole_old_Ei_own_pulled_power_frames
    (i : Fin 10) (r : ℕ) : Nonempty (ActualOriginalOldEiOwnPulledPowerFrames K i r) := by
  classical
  obtain ⟨C,hs,hKeep,_,hI,ht⟩ := originalActualOldMarkedFibrePolynomialCover_with_same_separator K i
  have hExist (b : Fin 2) : ∃ g : Γ(Y K,(W K i C b).val), IsRegular g ∧
      (∀ m : ℕ, IsSMulRegular Γ(Y K,(W K i C b).val) (g^m) ∧
        ((I K i)^m).ideal (W K i C b) = Ideal.span (Set.singleton (g^m))) ∧
      ∀ h : (⊤ : (Spec (B K i C b)).Opens) ≤ (a K i C b) ⁻¹ᵁ (W K i C b).val,
        (a K i C b).appLE (W K i C b).val ⊤ h g =
          (Scheme.ΓSpecIso (B K i C b)).inv.hom
            (coefficient (J K) (C.index b) C.sep (C.index b).val) :=
    original_coble_individual_Ei_own_cut_all_powers_same_regular_radius K i b C.sep C.index hs ht hI hKeep
  choose g hg hPow hRead using hExist
  have hBase (b : Fin 2) : (I K i).ideal (W K i C b) = Ideal.span (Set.singleton (g b)) := by
    simpa only [pow_one] using (hPow b 1).2
  let T₀ := (W K i C 0).val ⊓ (W K i C 1).val
  obtain ⟨u,_,hu,_,R,hR,hTrans⟩ :=
    original_coble_old_actual_separator_ambient_radius_transition K (C.index 0) (C.index 1) C.sep
      (g 0) (g 1) (hRead 0) (hRead 1)
  let b (j : Fin 2) : Γ(M K i r,U K i C j) :=
    actualNativePullSection (p K i) ((I K i)^r).sheaf (W K i C j).val
      (actualPowerIdealGeneratorSection (I K i) (W K i C j) (g j) (hBase j) r)
  let z : Γ(E K i,U K i C 0 ⊓ U K i C 1) := ((p K i).app T₀ R)^r
  refine ⟨⟨C,b,?_,z,?_,?_⟩⟩
  · intro j V hV
    exact (actual_native_pulled_ideal_generator_basis_on_each_subopen (p K i) ((I K i)^r)
      (W K i C j) ((g j)^r) (hPow j r).1 (hPow j r).2 V hV).surjective
  · exact actual_pulled_power_ideal_generator_transition (p K i) (I K i) (W K i C 0) (W K i C 1)
      T₀ inf_le_left inf_le_right (g 0) (g 1) (hBase 0) (hBase 1) R r hTrans
  · exact ((originalCobleWholeOldEiNativeLaurentRead K i C).map_pow _ r).trans
      (congrArg (fun x : standardBinaryLaurentRing K => x^r)
        (original_coble_whole_old_Ei_native_Laurent_radius_coefficient K i C u hu R hR))

end EPIPaperISexticProj.E0AlgebraicSpecialization
