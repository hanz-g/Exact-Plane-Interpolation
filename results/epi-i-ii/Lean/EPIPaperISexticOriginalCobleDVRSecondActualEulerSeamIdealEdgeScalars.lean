import EPIPaperISexticOriginalCobleDVRSecondActualEulerSeamCanonicalGenerators
import EPIActualAffineRefinementCoefficientNaturality

/-! The actual original seam ideal frames have inverse horizontal
square and inverse vertical first-power transition. The positive
scalar is exactly the named p_y/p_z unit of the same physical
full Laurent overlap, not a chosen scalar. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CobleSecondBlowupChart Scheme.Modules
open EPI.ActualAffineChartGlobalCoordinates EPI.ActualAffineRefinementCoefficientNaturality
open EPI.ActualOpenDualFrame
open EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev D := (originalCobleDVRSecondCentralGammaToW K (v K)).ker
private abbrev C (i j : Fin 2) := originalActualEulerSeamCellOpen K i j
private abbrev H (i j : Fin 2) := originalActualEulerSeamHOpen K i j
private abbrev V (i j : Fin 2) := originalActualEulerSeamVOpen K i j
private abbrev E (i j : Fin 2) := originalActualEulerSeamCellChart K i j
private abbrev EH (i j : Fin 2) := originalActualEulerSeamHChart K i j
private abbrev EV (i j : Fin 2) := originalActualEulerSeamVChart K i j
private abbrev g (i j : Fin 2) := originalActualEulerSeamCanonicalGenerator K i j
private abbrev P (i j : Fin 2) := originalCobleDVRSecondActualEulerSeamPolynomial K i j
private abbrev A (i j : Fin 2) := originalActualEulerSeamCanonicalIdealFrame K i j
private abbrev s (i j : Fin 2) := ambientCompatibleFrameSection (D K).sheaf (C K i j) (A K i j)
private abbrev hread (i j : Fin 2) := actualRefinementCoefficient (H K i j) (EH K i j).inv
private abbrev vread (i j : Fin 2) := actualRefinementCoefficient (V K i j) (EV K i j).inv

abbrev originalActualEulerSeamHorizontalScalar (i j : Fin 2) : Γ(W K,H K i j) :=
  (H K i j).topIso.hom (↑(originalActualEulerSeamYUnit K i j ^ (2 : ℤ)) : Γ((H K i j).toScheme,⊤))
abbrev originalActualEulerSeamVerticalScalar (i j : Fin 2) : Γ(W K,V K i j) :=
  (V K i j).topIso.hom (↑(originalActualEulerSeamZUnit K i j ^ (1 : ℕ)) : Γ((V K i j).toScheme,⊤))

private theorem actual_seam_read_restricted
    {X : Scheme.{u}} {B L : Type u} [CommRing B] [CommRing L]
    {U V : X.Opens} (h : U ≤ V)
    (e : U.toScheme ≅ Spec (CommRingCat.of L))
    (f : V.toScheme ≅ Spec (CommRingCat.of B))
    (r : B →+* L) (hr : e.inv≫X.homOfLE h=Spec.map (CommRingCat.ofHom r)≫f.inv)
    (a : Γ(X,V)) :
    actualRefinementCoefficient U e.inv (X.presheaf.map (homOfLE h).op a)=
      r (actualRefinementCoefficient V f.inv a) :=
  (actual_refinement_coefficient_nested_open h e.inv a).symm.trans
    ((congrArg (fun z => actualRefinementCoefficient V z a) hr).trans
      (actual_refinement_coefficient_precompose_Spec_map V f.inv r a))

private theorem hread_left (i j : Fin 2) :
    hread K i j ((W K).presheaf.map (homOfLE (show H K i j ≤ C K i j from inf_le_left)).op (g K i j))=
      standardBinaryProductHorizontalLaurentMap K false (P K i j) :=
  (actual_seam_read_restricted inf_le_left (EH K i j) (E K i j)
    _ (original_actual_Euler_seam_HChart_left K i j) (g K i j)).trans
      (congrArg (standardBinaryProductHorizontalLaurentMap K false)
        (original_actual_Euler_seam_canonical_generator_read K i j))

private theorem hread_right (i j : Fin 2) :
    hread K i j ((W K).presheaf.map (homOfLE (show H K i j ≤ C K i.rev j from inf_le_right)).op (g K i.rev j))=
      standardBinaryProductHorizontalLaurentMap K true (P K i.rev j) :=
  (actual_seam_read_restricted inf_le_right (EH K i j) (E K i.rev j)
    _ (original_actual_Euler_seam_HChart_right K i j) (g K i.rev j)).trans
      (congrArg (standardBinaryProductHorizontalLaurentMap K true)
        (original_actual_Euler_seam_canonical_generator_read K i.rev j))

private theorem vread_left (i j : Fin 2) :
    vread K i j ((W K).presheaf.map (homOfLE (show V K i j ≤ C K i j from inf_le_left)).op (g K i j))=
      standardBinaryProductVerticalLaurentMap K false (P K i j) :=
  (actual_seam_read_restricted inf_le_left (EV K i j) (E K i j)
    _ (original_actual_Euler_seam_VChart_left K i j) (g K i j)).trans
      (congrArg (standardBinaryProductVerticalLaurentMap K false)
        (original_actual_Euler_seam_canonical_generator_read K i j))

private theorem vread_right (i j : Fin 2) :
    vread K i j ((W K).presheaf.map (homOfLE (show V K i j ≤ C K i j.rev from inf_le_right)).op (g K i j.rev))=
      standardBinaryProductVerticalLaurentMap K true (P K i j.rev) :=
  (actual_seam_read_restricted inf_le_right (EV K i j) (E K i j.rev)
    _ (original_actual_Euler_seam_VChart_right K i j) (g K i j.rev)).trans
      (congrArg (standardBinaryProductVerticalLaurentMap K true)
        (original_actual_Euler_seam_canonical_generator_read K i j.rev))

private theorem hread_scalar (i j : Fin 2) :
    hread K i j (originalActualEulerSeamHorizontalScalar K i j)=
      (Polynomial.C (LaurentPolynomial.T 1) : (LaurentPolynomial K)[X])^2 := by
  let U := H K i j
  let u := originalActualEulerSeamYUnit K i j
  let cf := affineChartGlobalCoordinates (EH K i j)
  change cf (U.topIso.inv (U.topIso.hom (↑(u^(2:ℤ)) : Γ(U.toScheme,⊤))))=_
  rw [U.topIso.hom_inv_id_apply]
  have hu : (↑(u^(2:ℤ)) : Γ(U.toScheme,⊤))=(↑u : Γ(U.toScheme,⊤))^2 :=
    congrArg (fun a : (Γ(U.toScheme,⊤))ˣ => (↑a : Γ(U.toScheme,⊤))) (zpow_natCast u 2)
  rw [hu,map_pow,original_actual_Euler_seam_HChart_ratio K i j]

private theorem vread_scalar (i j : Fin 2) :
    vread K i j (originalActualEulerSeamVerticalScalar K i j)=
      (LaurentPolynomial.T 1 : LaurentPolynomial (K[X])) := by
  let U := V K i j
  let u := originalActualEulerSeamZUnit K i j
  let cf := affineChartGlobalCoordinates (EV K i j)
  change cf (U.topIso.inv (U.topIso.hom (↑(u^1) : Γ(U.toScheme,⊤))))=_
  rw [U.topIso.hom_inv_id_apply,pow_one]
  exact original_actual_Euler_seam_VChart_ratio K i j

private theorem hread_injective (i j : Fin 2) : Function.Injective (hread K i j) :=
  (affineChartGlobalCoordinates_injective (EH K i j)).comp
    (ConcreteCategory.bijective_of_isIso (H K i j).topIso.inv).injective
private theorem vread_injective (i j : Fin 2) : Function.Injective (vread K i j) :=
  (affineChartGlobalCoordinates_injective (EV K i j)).comp
    (ConcreteCategory.bijective_of_isIso (V K i j).topIso.inv).injective

theorem original_actual_Euler_seam_generator_horizontal (i j : Fin 2) :
    originalActualEulerSeamHorizontalScalar K i j *
      (W K).presheaf.map (homOfLE (show H K i j ≤ C K i.rev j from inf_le_right)).op (g K i.rev j)=
      (W K).presheaf.map (homOfLE (show H K i j ≤ C K i j from inf_le_left)).op (g K i j) := by
  apply hread_injective K i j
  rw [map_mul,hread_scalar,hread_right,hread_left]
  exact originalCobleDVRSecondActualEulerSeamPolynomial_horizontal K i j

theorem original_actual_Euler_seam_generator_vertical (i j : Fin 2) :
    originalActualEulerSeamVerticalScalar K i j *
      (W K).presheaf.map (homOfLE (show V K i j ≤ C K i j.rev from inf_le_right)).op (g K i j.rev)=
      (W K).presheaf.map (homOfLE (show V K i j ≤ C K i j from inf_le_left)).op (g K i j) := by
  apply vread_injective K i j
  rw [map_mul,vread_scalar,vread_right,vread_left]
  exact originalCobleDVRSecondActualEulerSeamPolynomial_vertical K i j

private theorem frame_read_restricted (i j : Fin 2) (T : (W K).Opens) (h : T≤C K i j) :
    (D K).sheafι.app T ((D K).sheaf.presheaf.map (homOfLE h).op (s K i j))=
      (W K).presheaf.map (homOfLE h).op (g K i j) :=
  ((D K).sheafι_app_map (homOfLE h) (s K i j)).trans
    (congrArg ((W K).presheaf.map (homOfLE h).op).hom
      (original_actual_Euler_seam_ideal_frame_inclusion K i j))

theorem original_actual_Euler_seam_ideal_frame_horizontal (i j : Fin 2) :
    originalActualEulerSeamHorizontalScalar K i j •
      (D K).sheaf.presheaf.map (homOfLE (show H K i j ≤ C K i.rev j from inf_le_right)).op (s K i.rev j)=
      (D K).sheaf.presheaf.map (homOfLE (show H K i j ≤ C K i j from inf_le_left)).op (s K i j) := by
  let T := H K i j
  let r : Γ(W K,T) := originalActualEulerSeamHorizontalScalar K i j
  let hr : T≤C K i.rev j := inf_le_right
  let hl : T≤C K i j := inf_le_left
  let x := (D K).sheaf.presheaf.map (homOfLE hr).op (s K i.rev j)
  let read : Γ((D K).sheaf,T) → Γ(W K,T) :=
    fun z => Scheme.Modules.Hom.app (X := W K) (D K).sheafι T z
  have hMul : read (r • x)=r*(read x) :=
    Scheme.Modules.Hom.app_smul (D K).sheafι r x
  apply (D K).sheafι_app_injective T
  change read (r • x)=read ((D K).sheaf.presheaf.map (homOfLE hl).op (s K i j))
  exact hMul.trans
    ((congrArg (r * ·) (frame_read_restricted K i.rev j T hr)).trans
      ((original_actual_Euler_seam_generator_horizontal K i j).trans
        (frame_read_restricted K i j T hl).symm))

theorem original_actual_Euler_seam_ideal_frame_vertical (i j : Fin 2) :
    originalActualEulerSeamVerticalScalar K i j •
      (D K).sheaf.presheaf.map (homOfLE (show V K i j ≤ C K i j.rev from inf_le_right)).op (s K i j.rev)=
      (D K).sheaf.presheaf.map (homOfLE (show V K i j ≤ C K i j from inf_le_left)).op (s K i j) := by
  let T := V K i j
  let r : Γ(W K,T) := originalActualEulerSeamVerticalScalar K i j
  let hr : T≤C K i j.rev := inf_le_right
  let hl : T≤C K i j := inf_le_left
  let x := (D K).sheaf.presheaf.map (homOfLE hr).op (s K i j.rev)
  let read : Γ((D K).sheaf,T) → Γ(W K,T) :=
    fun z => Scheme.Modules.Hom.app (X := W K) (D K).sheafι T z
  have hMul : read (r • x)=r*(read x) :=
    Scheme.Modules.Hom.app_smul (D K).sheafι r x
  apply (D K).sheafι_app_injective T
  change read (r • x)=read ((D K).sheaf.presheaf.map (homOfLE hl).op (s K i j))
  exact hMul.trans
    ((congrArg (r * ·) (frame_read_restricted K i j.rev T hr)).trans
      ((original_actual_Euler_seam_generator_vertical K i j).trans
        (frame_read_restricted K i j T hl).symm))

end EPIPaperISexticProj.E0AlgebraicSpecialization
