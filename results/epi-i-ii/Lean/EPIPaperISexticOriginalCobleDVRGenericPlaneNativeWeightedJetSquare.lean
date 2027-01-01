import EPIPaperISexticOriginalCobleDVRGenericPlaneNativeFatPointJetSite
import BiranIINativeWeightedLineKernel

/-! The actual native finite weighted tuple on the literal original
ten-mark generic Fin3 plane is exactly the original atSites Hasse
map, with Fin10 labels retained via the canonical univ subtype.
No separate points, affine chart or homogeneous source are chosen. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules BiranII
open BiranII.NativeWeightedLineKernel BiranII.NativeClosedLineDiagram
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIPaperI.CriticalProjectiveFormsFatPointJets
open EPIOneMarkedRees EPI.PolynomialJet
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev L := FractionRing (PowerSeries K)
private abbrev P := OriginalCobleDVRGenericPlane K
private abbrev G := planeGrading (L K)
private abbrev T (d : ℕ) := Proj.twistingSheaf (G K) (d : ℤ)
private abbrev m (i : Fin 10) := originalCobleDVRGenericProjectiveMark K v i
private abbrev p (i : Fin 10) := originalCobleDVRGenericMarks K v i
private abbrev J (i : Fin 10) := (m K v i).ker
private abbrev s : Finset (Fin 10) := Finset.univ
private abbrev Y (d : ℕ) (n : Fin 10 → ℕ) (i : s) :=
  Γ(nativePushPullLine ((J K v i.val)^n i.val).subschemeι (T K d),⊤)
private abbrev C (n : Fin 10 → ℕ) (i : Fin 10) :=
  MvPolynomial (Fin 2) (L K) ⧸ markedIdeal (p K v i)^n i
local instance actual_generic_weighted_square_ground : (P K).Over (Spec (CommRingCat.of (L K))) :=
  ⟨Proj.toSpecCoeff (R := L K) (G K)⟩

theorem original_coble_actual_generic_marked_weighted_jet_square (d : ℕ) (n : Fin 10 → ℕ) :
    ∃ (eSource : Lower (L K) (d+1) ≃ₗ[L K] Γ(T K d,⊤))
      (eTarget : (∀ i : s, Y K v d n i) ≃ₗ[L K] Targets (L K) n),
      ∀ c : Lower (L K) (d+1),
        eTarget (nativeGroundWeightedTupleEval (L K) s (J K v) n (T K d) (eSource c)) =
          BiranII.atSites n (p K v) (d+1) c := by
  let eM := originalCobleDVRGenericPlaneNativeHomogeneousSource K d
  let eSource := (formsOfJetCoefficients d).trans eM
  have hSites (i : Fin 10) :
      ∃ e : Y K v d n (⟨i,Finset.mem_univ i⟩ : s) ≃ₗ[L K] C K v n i,
        ∀ F : G K d,
          e ((nativePushPullLineUnit ((J K v i)^n i).subschemeι (T K d)).app ⊤ (eM F)) =
            Ideal.Quotient.mk (markedIdeal (p K v i)^n i) (TauCeti.dehomogenize (R := L K) (0 : Fin 3) F.val) :=
    original_Coble_actual_generic_plane_native_fat_point_jet_site K v i (n i) d
  choose eSite heSite using hSites
  let eValues : (∀ i : s, Y K v d n i) ≃ₗ[L K] LocalValues n (p K v) := {
    toFun := fun z i => eSite i (z ⟨i,Finset.mem_univ i⟩)
    invFun := fun z i => (eSite i.val).symm (z i.val)
    left_inv := by
      intro z
      funext i
      rcases i with ⟨i,hi⟩
      exact (eSite i).symm_apply_apply _
    right_inv := by
      intro z
      funext i
      exact (eSite i).apply_symm_apply _
    map_add' := by
      intro z w
      funext i
      exact (eSite i).map_add _ _
    map_smul' := by
      intro r z
      funext i
      exact (eSite i).map_smul _ _ }
  let eTarget := eValues.trans (localJet n (p K v))
  have hSquare (F : G K d) :
      eValues (nativeGroundWeightedTupleEval (L K) s (J K v) n (T K d) (eM F)) =
        originalFatPointValues n (p K v) d F := by
    funext i
    exact (heSite i F).trans (originalFatPointValues_literal n (p K v) d F i).symm
  refine ⟨eSource,eTarget,?_⟩
  intro c
  change localJet n (p K v) (eValues (nativeGroundWeightedTupleEval (L K) s (J K v) n (T K d)
    (eM (formsOfJetCoefficients d c)))) = _
  rw [hSquare]
  exact original_fat_point_jet_square n (p K v) d c

end EPIPaperISexticProj.E0AlgebraicSpecialization
