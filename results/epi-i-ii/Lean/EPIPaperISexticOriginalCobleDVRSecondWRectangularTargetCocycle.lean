import EPIPaperISexticOriginalCobleDVRSecondGlobalWPolynomialReadback
import EPIActualNativeDirectSubopenFrameTransition
import EPISchemeNativeCoverRectangularFrameTransitions

/-! Original §13.3 W target frame cocycle, conditional on the real
four subopens and both native overlap families. The original target
is fixed. The candidate comparison module supplies its own real
frames, not any global comparison. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativeLaurentChartReadback EPI.ActualOpenModuleFrame
open EPI.SchemeNativeCoverFrameCocycle
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

abbrev OriginalCobleWRectangularAxis : Type u := ULift.{u} (Fin 2)
abbrev OriginalCobleWRectangularCell : Type u :=
  OriginalCobleWRectangularAxis.{u} × OriginalCobleWRectangularAxis.{u}

private abbrev Ax := OriginalCobleWRectangularAxis.{u}
private abbrev Cell := OriginalCobleWRectangularCell.{u}
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev P (d t : ℕ) := OriginalCobleActualWPolynomialFrameChart K v d t
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

/-- Same literal double pullback as the actual W native coefficient
module; in particular this is not the image of its inclusion after
restriction to W. -/
abbrev originalCobleWRectangularNativeTarget (d : ℕ) : (W K v).Modules :=
  (pullback (originalCobleDVRSecondGlobalWToCentral K v)).obj
    ((pullback (originalCobleDVRSecondCentralToGlobal K v)).obj
      (originalCobleDVRSecondExtendingTarget K v d (d/6)))

structure OriginalCobleWRectangularActualCover (d t : ℕ) where
  chart : Cell → P K v d t
  cover : (⨆ p, (chart p).U) = ⊤
  mixed : ∀ (a b k l : Ax), (chart (a,k)).U ⊓ (chart (b,l)).U ≤ (chart (a,l)).U

namespace OriginalCobleWRectangularActualCover

variable {K v} {d t : ℕ}
abbrev U (C : OriginalCobleWRectangularActualCover K v d t) (p : Cell) : (W K v).Opens :=
  (C.chart p).U

abbrev over (C : OriginalCobleWRectangularActualCover K v d t) (p q : Cell) : (W K v).Opens :=
  C.U p ⊓ C.U q

abbrev ModelFrames (C : OriginalCobleWRectangularActualCover K v d t) (N : (W K v).Modules) :=
  ∀ p : Cell, O (C.U p).toScheme ≅ N.restrict (C.U p).ι

abbrev orig₀ (C : OriginalCobleWRectangularActualCover K v d t) (p q : Cell) :=
  nativeDirectSubopenFrame (show C.over p q ≤ C.U p from inf_le_left)
    (originalCobleWRectangularNativeTarget K v d) (C.chart p).targetFrame

abbrev orig₁ (C : OriginalCobleWRectangularActualCover K v d t) (p q : Cell) :=
  nativeDirectSubopenFrame (show C.over p q ≤ C.U q from inf_le_right)
    (originalCobleWRectangularNativeTarget K v d) (C.chart q).targetFrame

abbrev model₀ (C : OriginalCobleWRectangularActualCover K v d t) {N : (W K v).Modules}
    (F : C.ModelFrames N) (p q : Cell) :=
  nativeDirectSubopenFrame (show C.over p q ≤ C.U p from inf_le_left) N (F p)

abbrev model₁ (C : OriginalCobleWRectangularActualCover K v d t) {N : (W K v).Modules}
    (F : C.ModelFrames N) (p q : Cell) :=
  nativeDirectSubopenFrame (show C.over p q ≤ C.U q from inf_le_right) N (F q)

end OriginalCobleWRectangularActualCover

section Edges
variable {K v} {d t : ℕ}
variable (C : OriginalCobleWRectangularActualCover K v d t) {N : (W K v).Modules}
variable (F : C.ModelFrames N)

private abbrev R (p q : Cell) := Γ((C.over p q).toScheme,⊤)
private abbrev H {R : Type u} [CommRing R] (y : Rˣ) (d q : ℕ) : R :=
  (↑(y^(2*(q : ℤ))) : R) * ((↑(y^(-(40*(q : ℤ)))) : R) * (↑(y^(6*(d : ℤ))) : R))
private abbrev exponent (d q : ℕ) : ℤ := 6*(d : ℤ)-38*(q : ℤ)

private theorem horizontal_target_power {R : Type u} [CommRing R] (y : Rˣ) (d q : ℕ) :
    H y d q = (↑(y^(exponent d q)) : R) := by
  change (↑(y^(2*(q : ℤ))) : R) * ((↑(y^(-(40*(q : ℤ)))) : R) * (↑(y^(6*(d : ℤ))) : R)) =
    (↑(y^(exponent d q)) : R)
  rw [← Units.val_mul,← Units.val_mul,← zpow_add,← zpow_add]
  exact congrArg (fun a : ℤ => (↑(y^a) : R)) (by dsimp [exponent]; ring)

/-- Same genuine units from the two full original native overlaps.
For reversed edges use the reciprocal unit, for a constant edge use
one. The cover data itself makes no assertion that these exist. -/
structure OriginalCobleWRectangularTargetEdges where
  z : ∀ (a k l : Ax), (R C (a,k) (a,l))ˣ
  y : ∀ (a b l : Ax), (R C (a,l) (b,l))ˣ
  verticalActual : ∀ (a k l : Ax),
    (C.orig₁ (a,k) (a,l)).hom =
      (O (C.over (a,k) (a,l)).toScheme).globalSectionsSmul
        (↑((z a k l)^(d/6)) : R C (a,k) (a,l)) ≫ (C.orig₀ (a,k) (a,l)).hom
  verticalModel : ∀ (a k l : Ax),
    (C.model₁ F (a,k) (a,l)).hom =
      (O (C.over (a,k) (a,l)).toScheme).globalSectionsSmul
        (↑((z a k l)^(d/6)) : R C (a,k) (a,l)) ≫ (C.model₀ F (a,k) (a,l)).hom
  horizontalActual : ∀ (a b l : Ax),
    (C.orig₁ (a,l) (b,l)).hom =
      (O (C.over (a,l) (b,l)).toScheme).globalSectionsSmul
        (H (y a b l) d (d/6)) ≫ (C.orig₀ (a,l) (b,l)).hom
  horizontalModel : ∀ (a b l : Ax),
    (C.model₁ F (a,l) (b,l)).hom =
      (O (C.over (a,l) (b,l)).toScheme).globalSectionsSmul
        (↑((y a b l)^(exponent d (d/6))) : R C (a,l) (b,l)) ≫
          (C.model₀ F (a,l) (b,l)).hom

def originalCobleWRectangularOriginalTargetFrames :
    NativeCoverFrames (fun p => C.U p) (originalCobleWRectangularNativeTarget K v d) where
  frame p := ambientCompatibleFrameSection _ _ (C.chart p).targetFrame
  basis p := ambientCompatibleFrameSection_bijective _ _ (C.chart p).targetFrame

def originalCobleWRectangularModelFrames :
    NativeCoverFrames (fun p => C.U p) N where
  frame p := ambientCompatibleFrameSection N _ (F p)
  basis p := ambientCompatibleFrameSection_bijective N _ (F p)

theorem original_Coble_W_rectangular_target_actual_frame_cocycle
    (Hedges : OriginalCobleWRectangularTargetEdges C F) :
    SameNativeFrameTransitions (originalCobleWRectangularOriginalTargetFrames C)
      (originalCobleWRectangularModelFrames C F) := by
  refine sameNativeFrameTransitions_of_rectangular_edges _ _ C.mixed ?_ ?_
  · intro a k l
    let R₀ := C.over (a,k) (a,l)
    let r : Γ(R₀.toScheme,⊤) := ↑((Hedges.z a k l)^(d/6))
    exact ⟨R₀.topIso.hom r,
      native_direct_subopen_frame_transition_as_ambient_sections
        (originalCobleWRectangularNativeTarget K v d) inf_le_left inf_le_right
        (C.chart (a,k)).targetFrame (C.chart (a,l)).targetFrame r (Hedges.verticalActual a k l),
      native_direct_subopen_frame_transition_as_ambient_sections
        N inf_le_left inf_le_right (F (a,k)) (F (a,l)) r (Hedges.verticalModel a k l)⟩
  · intro a b l
    let R₀ := C.over (a,l) (b,l)
    let r : Γ(R₀.toScheme,⊤) := ↑((Hedges.y a b l)^(exponent d (d/6)))
    have ho : (C.orig₁ (a,l) (b,l)).hom =
        (O R₀.toScheme).globalSectionsSmul r ≫ (C.orig₀ (a,l) (b,l)).hom :=
      (Hedges.horizontalActual a b l).trans
        (congrArg (fun s : Γ(R₀.toScheme,⊤) =>
          (O R₀.toScheme).globalSectionsSmul s ≫ (C.orig₀ (a,l) (b,l)).hom)
          (horizontal_target_power (Hedges.y a b l) d (d/6)))
    exact ⟨R₀.topIso.hom r,
      native_direct_subopen_frame_transition_as_ambient_sections
        (originalCobleWRectangularNativeTarget K v d) inf_le_left inf_le_right
        (C.chart (a,l)).targetFrame (C.chart (b,l)).targetFrame r ho,
      native_direct_subopen_frame_transition_as_ambient_sections
        N inf_le_left inf_le_right (F (a,l)) (F (b,l)) r (Hedges.horizontalModel a b l)⟩

end Edges
end EPIPaperISexticProj.E0AlgebraicSpecialization
