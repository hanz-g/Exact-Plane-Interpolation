import EPIPaperISexticOriginalCobleWActualReferenceVerticalFirstTwistWitness
import EPIPaperISexticOriginalCobleWActualChosenEulerSameAffineData

/-! A reference edge for the exact all-row physical Euler atlas.
Both selected native row records retain the original index, and the
same genuine first-twist frame on the old affine is used for the two
native Rees opens. Transport exact data equality, not an abstract
comparison of arbitrary trivializations. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory BiranII AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSignedProjPulledFrames EPI.NativeRectangularHomFrame
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev AData := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev QData (a : AData K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K a
private abbrev PData (a : AData K) (q : QData K a) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K a q
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev I (U : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal U
private abbrev N (U : (Y K).affineOpens) (r : actualReesIndex (I K U)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K (v K) U r).val
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
private abbrev W₀ := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev f := originalCobleDVRSecondGlobalWToSecond K (v K)
private abbrev π := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev MA (d : ℕ) := originalCobleDVRSecondExtendingAmbient K (v K) d (d/6)
private abbrev L (d : ℕ) := originalCobleDVRFirstMarkedPlaneTwist K (v K) d (2*(d/6))
private abbrev H (U : (Y K).affineOpens) (r s : actualReesIndex (I K U)) :=
  originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K (v K) U r s
private abbrev Xo (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i)
private abbrev c (a : Ax.{u}) (j : Fin 2) : Cell.{u} := (a,ULift.up j)
private abbrev E (p_z : W₀ K ⟶ Proj (grade K)) (a : Ax.{u}) (j k : Fin 2) :=
  C K (v K) p_z (c a j)⊓C K (v K) p_z (c a k)
private abbrev coord (j k : Fin 2) := Proj.awayToSection (grade K) (MvPolynomial.X j)
  (TauCeti.MvPolynomial.awayXRatio (R := K) j k)
attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion
private abbrev J (a : AData K) (q : QData K a) (p : PData K a q) (d : ℕ) (i : Cell.{u}) :=
  OriginalCobleWActualEulerFramedIndex K a q p d i
private abbrev D (p_z : W₀ K ⟶ Proj (grade K)) (d : ℕ) (p : Cell.{u}) :=
  OriginalCobleWNativePhysicalCellFrameData K (v K) p_z d p
private abbrev F (a : AData K) (q : QData K a) (p : PData K a q) (p_z : W₀ K ⟶ Proj (grade K))
    (d : ℕ) (i : Cell.{u}) (j : J K a q p d i) := originalCobleWActualEulerPhysicalFrameData K a q p p_z d i j

abbrev OriginalCobleWActualReferenceVerticalPairWitness
    (p_z : W₀ K ⟶ Proj (grade K)) (d : ℕ) (a : Ax.{u}) (j k : Fin 2)
    (A₀ : D K p_z d (c a j)) (A₁ : D K p_z d (c a k)) : Prop :=
  OriginalCobleWNativeReferenceVerticalPairWitness K (v K) p_z d a j k A₀ A₁

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_reference_vertical_witness_from_chosen_same_affine_rows
    (a : AData K) (q : QData K a) (p : PData K a q) (p_z : W₀ K ⟶ Proj (grade K)) (d : ℕ)
    (b : Ax.{u}) (j k : Fin 2)
    (R₀ : OriginalCobleWActualEulerNativeRowChoice K a q p b.down j)
    (R₁ : OriginalCobleWActualEulerNativeRowChoice K a q p b.down k)
    (U : (Y K).affineOpens) (r s : actualReesIndex (I K U))
    (hR₀ : originalCobleWActualEulerNativeChosenRow K R₀=⟨U,r⟩)
    (hR₁ : originalCobleWActualEulerNativeChosenRow K R₁=⟨U,s⟩)
    (e : O U.val.toScheme ≅ (L K d).restrict U.val.ι)
    (h₀ : (f K)⁻¹ᵁ H K U r s≤p_z⁻¹ᵁ Xo K j)
    (h : (originalCobleWNativeOverlapRatioElementData K (v K) U r s).closed =
      ((f K)⁻¹ᵁ H K U r s).topIso.inv (p_z.appLE (Xo K j) ((f K)⁻¹ᵁ H K U r s) h₀ (coord K j k)))
    (x : W₀ K) (hx : x∈E K p_z b j k)
    (hr : f K x∈N K U r) (hs : f K x∈N K U s) :
    ∃ i₀ : J K a q p d (c b j), ∃ i₁ : J K a q p d (c b k),
      OriginalCobleWActualReferenceVerticalPairWitness K p_z d b j k
        (F K a q p p_z d (c b j) i₀) (F K a q p p_z d (c b k) i₁) := by
  let y := π K (f K x)
  have hy : y∈U.val := (original_Coble_second_principal_chart_over_actual_first_affine K (v K) U r) hr
  let hD := originalCobleDVRFirst_nonempty_affine_sections_domain K (v K) U y hy
  obtain ⟨i₀,hi₀⟩ := original_Coble_W_actual_chosen_Euler_row_same_affine_framed_data K a q p p_z d
    (c b j) R₀ ⟨U,r⟩ hR₀ y hy e
  obtain ⟨i₁,hi₁⟩ := original_Coble_W_actual_chosen_Euler_row_same_affine_framed_data K a q p p_z d
    (c b k) R₁ ⟨U,s⟩ hR₁ y hy e
  exact ⟨i₀,i₁,(congrArg₂ (OriginalCobleWActualReferenceVerticalPairWitness K p_z d b j k) hi₀ hi₁).mpr
    (original_Coble_W_native_reference_vertical_first_twist_witness K (v K) p_z d U r s hD e b j k h₀ h x hx hr hs)⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
