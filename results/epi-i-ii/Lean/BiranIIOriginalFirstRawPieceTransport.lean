import BiranIIOriginalFirstCenterRelativeGlued

/-! Raw marked/off piece readback for the original first Rees diagram.
The selected chart scheme and its actual arrow to the original parameter
product are retained.  Only the equality of the raw tag is transported.
The statements are at a variable original surface and roster so that a
later concrete GL₂ specialization does not unfold a projective plane. -/
namespace BiranII.OriginalFirstRawPieceTransport
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits reesAlgebra
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalFirstCenterChartRees
open BiranII.OriginalFirstCenterAffineRange BiranII.OriginalAbsoluteFirstCenterCover
open BiranII.OriginalFirstCenterRelativeIndex BiranII.OriginalFirstCenterRelativeSourceDiagram
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
theorem cast_first_tag_marked {X : Scheme.{u}} {ι : Type w}
    {U U' : ι → X.Opens} {W : X.Opens}
    (hU : U = U') (h : FirstCenterTag U W = FirstCenterTag U' W)
    (i : ι) :
    cast h (FirstCenterTag.marked (U := U) (W := W) i) =
      FirstCenterTag.marked (U := U') (W := W) i := by
  subst U'
  rfl

theorem cast_first_tag_off {X : Scheme.{u}} {ι : Type w}
    {U U' : ι → X.Opens} {W : X.Opens}
    (hU : U = U') (h : FirstCenterTag U W = FirstCenterTag U' W)
    (T : X.Opens) (hT : T ≤ W) :
    cast h (FirstCenterTag.off (U := U) (W := W) T hT) =
      FirstCenterTag.off (U := U') (W := W) T hT := by
  subst U'
  rfl

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w}
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)
local notation "Tb" => (ActualFirstGlueTag (π := π) (A := A) (v := v) (hv := hv) (I := I))
local notation "pc" => (originalFirstReesPiece (π := π) (A := A) (v := v) (hv := hv) (I := I))
local notation "pb" => (originalFirstReesComponent (π := π) (A := A) (v := v) (hv := hv) (I := I))
local notation "Pb" i:arg => (Proj (grade (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))))
local notation "qb" i:arg => (Proj.toSpecCoeff (R := Polynomial (A i))
  (grade (originalFirstCenterChartIdeal (v := v i) (π := π) (hv := hv i) (I := I))))

def actualOriginalFirstRawMarkedPieceIso
    (a : Tb) (i : ι) (h : a = FirstCenterTag.marked i) : pc a ≅ Pb i :=
  eqToIso (congrArg pc h)

theorem actual_original_first_raw_marked_piece_iso_to_product
    (a : Tb) (i : ι) (h : a = FirstCenterTag.marked i) :
    (actualOriginalFirstRawMarkedPieceIso π A v hv I a i h).hom ≫
      (qb i ≫ originalSurfaceAffineParameterMap (v := v i) (π := π) (hv := hv i)) =
    pb a ≫ a.baseOpen.ι := by
  subst a
  change (eqToHom rfl : Pb i ⟶ Pb i) ≫
    (qb i ≫ originalSurfaceAffineParameterMap (v := v i) (π := π) (hv := hv i)) =
    (qb i ≫ originalFirstChartBaseFactor (v := v i) (π := π) (hv := hv i)) ≫
      (Subtype.val (originalFirstCenterAffineRange (v := v i) (π := π) (hv := hv i))).ι
  rw [eqToHom_refl, Category.id_comp]
  exact ((Category.assoc _ _ _).trans
    (congrArg (fun f => qb i ≫ f)
      (actual_original_first_chart_base_factor_fac (v := v i) (π := π) (hv := hv i)))).symm

def actualOriginalFirstRawOffPieceIso
    (a : Tb) (T : (pullback π (originalParameterProjection k)).Opens)
    (hT : T ≤ originalAbsoluteFirstCenterOffSupport (π := π) I)
    (h : a = FirstCenterTag.off T hT) : pc a ≅ T.toScheme :=
  eqToIso (congrArg pc h)

theorem actual_original_first_raw_off_piece_iso_to_product
    (a : Tb) (T : (pullback π (originalParameterProjection k)).Opens)
    (hT : T ≤ originalAbsoluteFirstCenterOffSupport (π := π) I)
    (h : a = FirstCenterTag.off T hT) :
    (actualOriginalFirstRawOffPieceIso π A v hv I a T hT h).hom ≫ T.ι =
    pb a ≫ a.baseOpen.ι := by
  subst a
  rfl

end
end BiranII.OriginalFirstRawPieceTransport
