import EPIPaperISexticOriginalCobleDVRSecondActualWNamedHZeroCellCoordinate
import EPIPaperISexticOriginalCobleDVRSecondActualWNamedHZeroLaurentScalars
import EPIPaperISexticOriginalCobleWNamedDegreeHorizontalSectionScalar
import EPIPaperISexticOriginalCobleWNamedDegreeVerticalSectionScalar

/-! Both directions of the actual named line section overlap
equations. The same physical Laurent charts and literal named
tensor frames are used for restriction and reverse gluing. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules LaurentPolynomial
open EPI.SchemeNativeCoverFrameCocycle EPI.ActualAffineChartGlobalCoordinates
open EPI.ActualAffineRefinementCoefficientNaturality
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u

namespace EPI.ActualNamedWFrameOverlap
variable {X : Scheme.{u}} {ι : Type u} {c : ι → X.Opens} {M : X.Modules}

theorem scaled_frame_overlap_iff (F : NativeCoverFrames c M) (i j : ι)
    (a : Γ(X,c i)) (b : Γ(X,c j)) (r : Γ(X,c i⊓c j))
    (hr : F.on j (c i⊓c j) inf_le_right = r • F.on i (c i⊓c j) inf_le_left) :
    let U := c i⊓c j
    let f := homOfLE (show U≤c i from inf_le_left)
    let g := homOfLE (show U≤c j from inf_le_right)
    M.presheaf.map f.op (F.linearEquiv i (c i) le_rfl a)=
        M.presheaf.map g.op (F.linearEquiv j (c j) le_rfl b) ↔
      X.presheaf.map f.op a = X.presheaf.map g.op b * r := by
  let U := c i⊓c j
  let f := homOfLE (show U≤c i from inf_le_left)
  let g := homOfLE (show U≤c j from inf_le_right)
  change M.presheaf.map f.op (a • F.on i (c i) le_rfl)=
    M.presheaf.map g.op (b • F.on j (c j) le_rfl) ↔ _
  rw [M.map_smul,M.map_smul,F.restrict_on i f inf_le_left le_rfl,
    F.restrict_on j g inf_le_right le_rfl,hr,← mul_smul]
  let A : Γ(X,U) := X.presheaf.map f.op a
  let B : Γ(X,U) := X.presheaf.map g.op b * r
  change A • F.on i U inf_le_left = B • F.on i U inf_le_left ↔ A=B
  constructor
  · intro he
    exact (F.basis i U inf_le_left).injective he
  · intro he
    exact congrArg (fun x : Γ(X,U) => x • F.on i U inf_le_left) he

theorem refinement_read_of_actual_chart_square
    {A B : Type u} [CommRing A] [CommRing B] {U V : X.Opens} (h : U≤V)
    (e : U.toScheme ≅ Spec (CommRingCat.of B)) (f : V.toScheme ≅ Spec (CommRingCat.of A))
    (r : A →+* B) (hr : e.inv≫X.homOfLE h=Spec.map (CommRingCat.ofHom r)≫f.inv)
    (a : Γ(X,V)) :
    actualRefinementCoefficient U e.inv (X.presheaf.map (homOfLE h).op a)=
      r (actualRefinementCoefficient V f.inv a) :=
  (actual_refinement_coefficient_nested_open h e.inv a).symm.trans
    ((congrArg (fun z => actualRefinementCoefficient V z a) hr).trans
      (actual_refinement_coefficient_precompose_Spec_map V f.inv r a))

theorem refinement_read_injective {A : Type u} [CommRing A] (U : X.Opens)
    (e : U.toScheme ≅ Spec (CommRingCat.of A)) :
    Function.Injective (actualRefinementCoefficient U e.inv) :=
  (affineChartGlobalCoordinates_injective e).comp
    (ConcreteCategory.bijective_of_isIso U.topIso.inv).injective

end EPI.ActualNamedWFrameOverlap

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj EPIPaperI.CobleSecondBlowupChart OriginalWNativeHomGeometry
open EPI.ActualNamedWFrameOverlap
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev W₀ := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev B := (K[X])[X]
private abbrev c (i j : Fin 2) : Cell.{u} := (⟨i⟩,⟨j⟩)
private abbrev C₀ (p : Cell.{u}) := C K (v K) (z K) p
private abbrev E (p : Cell.{u}) := originalActualEulerSeamCellChart K p.1.down p.2.down
private abbrev M (h : ℤ) (q : ℕ) := originalCobleWNamedBidegreeLine K (v K) (z K) h q
private abbrev F (h : ℤ) (q : ℕ) := originalCobleWNamedBidegreeDegreeSectionFrames K (v K) (z K) h q
private abbrev R (p : Cell.{u}) := originalActualWNamedCellRingRead K p
private abbrev H (i j : Fin 2) := originalActualEulerSeamHOpen K i j
private abbrev V (i j : Fin 2) := originalActualEulerSeamVOpen K i j
private abbrev EH (i j : Fin 2) := originalActualEulerSeamHChart K i j
private abbrev EV (i j : Fin 2) := originalActualEulerSeamVChart K i j

def originalActualWNamedPolynomialSection (h : ℤ) (q : ℕ) (p : Cell.{u}) (P : B K) :
    Γ(M K h q,C₀ K p) :=
  (F K h q).linearEquiv p (C₀ K p) le_rfl ((R K p).symm P)

theorem original_actual_W_named_polynomial_section_of_global_coordinate (h : ℤ) (q : ℕ)
    (p : Cell.{u}) (s : Γ(M K h q,⊤)) :
    originalActualWNamedPolynomialSection K h q p (originalActualWNamedHZeroCellCoordinate K h q p s)=
      (M K h q).presheaf.map (C₀ K p).leTop.op s := by
  rw [original_actual_W_named_HZero_cell_coordinate_apply]
  change (F K h q).linearEquiv p (C₀ K p) le_rfl
    ((R K p).symm ((R K p) (((F K h q).linearEquiv p (C₀ K p) le_rfl).symm
      ((M K h q).presheaf.map (C₀ K p).leTop.op s))))=_
  rw [RingEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply]

theorem original_actual_W_named_HZero_coordinate_of_restricted_polynomial (h : ℤ) (q : ℕ)
    (p : Cell.{u}) (s : Γ(M K h q,⊤)) (P : B K)
    (he : (M K h q).presheaf.map (C₀ K p).leTop.op s =
      originalActualWNamedPolynomialSection K h q p P) :
    originalActualWNamedHZeroCellCoordinate K h q p s=P := by
  change (R K p) (((F K h q).linearEquiv p (C₀ K p) le_rfl).symm
    ((M K h q).presheaf.map (C₀ K p).leTop.op s))=P
  rw [he]
  change (R K p) (((F K h q).linearEquiv p (C₀ K p) le_rfl).symm
    ((F K h q).linearEquiv p (C₀ K p) le_rfl ((R K p).symm P)))=P
  rw [LinearEquiv.symm_apply_apply,RingEquiv.apply_symm_apply]

private theorem read_inverse (p : Cell.{u}) (P : B K) :
    actualRefinementCoefficient (C₀ K p) (E K p).inv ((R K p).symm P)=P :=
  (original_actual_W_named_cell_ring_read_eq K p ((R K p).symm P)).symm.trans ((R K p).apply_symm_apply P)

set_option maxRecDepth 1600 in
theorem original_actual_W_named_polynomial_horizontal_agree_iff (h : ℤ) (q : ℕ)
    (i j : Fin 2) (P Q : B K) :
    let p := c i j
    let p' := c i.rev j
    let U := H K i j
    (M K h q).presheaf.map (homOfLE (show U≤C₀ K p from inf_le_left)).op
        (originalActualWNamedPolynomialSection K h q p P)=
      (M K h q).presheaf.map (homOfLE (show U≤C₀ K p' from inf_le_right)).op
        (originalActualWNamedPolynomialSection K h q p' Q) ↔
      standardBinaryProductHorizontalLaurentMap K false P=
        standardBinaryProductHorizontalLaurentMap K true Q * Polynomial.C (T h) := by
  let p := c i j
  let p' := c i.rev j
  let U := H K i j
  let r := originalActualWNamedHorizontalScalar K h i j
  let l := homOfLE (show U≤C₀ K p from inf_le_left)
  let l' := homOfLE (show U≤C₀ K p' from inf_le_right)
  let a := (R K p).symm P
  let b := (R K p').symm Q
  let e := actualRefinementCoefficient U (EH K i j).inv
  have hr : (F K h q).on p' U inf_le_right=r • (F K h q).on p U inf_le_left :=
    original_Coble_W_named_degree_horizontal_section_scalar K (v K) (z K) h q ⟨i⟩ ⟨i.rev⟩ ⟨j⟩
  have hl : e ((W₀ K).presheaf.map l.op a)=standardBinaryProductHorizontalLaurentMap K false P :=
    (refinement_read_of_actual_chart_square inf_le_left (EH K i j) (E K p) _
      (original_actual_Euler_seam_HChart_left K i j) a).trans
      (congrArg (standardBinaryProductHorizontalLaurentMap K false) (read_inverse K p P))
  have hl' : e ((W₀ K).presheaf.map l'.op b)=standardBinaryProductHorizontalLaurentMap K true Q :=
    (refinement_read_of_actual_chart_square inf_le_right (EH K i j) (E K p') _
      (original_actual_Euler_seam_HChart_right K i j) b).trans
      (congrArg (standardBinaryProductHorizontalLaurentMap K true) (read_inverse K p' Q))
  have hR := original_actual_W_named_horizontal_signed_scalar_read K h i j
  have hMul : e ((W₀ K).presheaf.map l'.op b*r)=
      standardBinaryProductHorizontalLaurentMap K true Q * Polynomial.C (T h) :=
    (map_mul e _ _).trans (congrArg₂ (·*·) hl' hR)
  exact (scaled_frame_overlap_iff (F K h q) p p' a b r hr).trans
    ⟨fun he => hl.symm.trans ((congrArg e he).trans hMul),
      fun he => (refinement_read_injective U (EH K i j)) (hl.trans (he.trans hMul.symm))⟩

set_option maxRecDepth 1600 in
theorem original_actual_W_named_polynomial_vertical_agree_iff (h : ℤ) (q : ℕ)
    (i j : Fin 2) (P Q : B K) :
    let p := c i j
    let p' := c i j.rev
    let U := V K i j
    (M K h q).presheaf.map (homOfLE (show U≤C₀ K p from inf_le_left)).op
        (originalActualWNamedPolynomialSection K h q p P)=
      (M K h q).presheaf.map (homOfLE (show U≤C₀ K p' from inf_le_right)).op
        (originalActualWNamedPolynomialSection K h q p' Q) ↔
      standardBinaryProductVerticalLaurentMap K false P=
        standardBinaryProductVerticalLaurentMap K true Q * T (q:ℤ) := by
  let p := c i j
  let p' := c i j.rev
  let U := V K i j
  let r := originalActualWNamedVerticalScalar K q i j
  let l := homOfLE (show U≤C₀ K p from inf_le_left)
  let l' := homOfLE (show U≤C₀ K p' from inf_le_right)
  let a := (R K p).symm P
  let b := (R K p').symm Q
  let e := actualRefinementCoefficient U (EV K i j).inv
  have hr : (F K h q).on p' U inf_le_right=r • (F K h q).on p U inf_le_left :=
    original_Coble_W_named_degree_vertical_section_scalar K (v K) (z K) h q ⟨i⟩ ⟨j⟩ ⟨j.rev⟩
  have hl : e ((W₀ K).presheaf.map l.op a)=standardBinaryProductVerticalLaurentMap K false P :=
    (refinement_read_of_actual_chart_square inf_le_left (EV K i j) (E K p) _
      (original_actual_Euler_seam_VChart_left K i j) a).trans
      (congrArg (standardBinaryProductVerticalLaurentMap K false) (read_inverse K p P))
  have hl' : e ((W₀ K).presheaf.map l'.op b)=standardBinaryProductVerticalLaurentMap K true Q :=
    (refinement_read_of_actual_chart_square inf_le_right (EV K i j) (E K p') _
      (original_actual_Euler_seam_VChart_right K i j) b).trans
      (congrArg (standardBinaryProductVerticalLaurentMap K true) (read_inverse K p' Q))
  have hR := original_actual_W_named_vertical_scalar_read K q i j
  have hMul : e ((W₀ K).presheaf.map l'.op b*r)=
      standardBinaryProductVerticalLaurentMap K true Q * T (q:ℤ) :=
    (map_mul e _ _).trans (congrArg₂ (·*·) hl' hR)
  exact (scaled_frame_overlap_iff (F K h q) p p' a b r hr).trans
    ⟨fun he => hl.symm.trans ((congrArg e he).trans hMul),
      fun he => (refinement_read_injective U (EV K i j)) (hl.trans (he.trans hMul.symm))⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
