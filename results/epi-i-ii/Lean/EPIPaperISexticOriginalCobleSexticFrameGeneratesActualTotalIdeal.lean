import EPIPaperISexticOriginalCobleCubicSquareActualPlaneSection
import EPIPaperISexticOriginalCoblePlaneSexticIdealAmbientImage
import EPIActualIdealAffineComapThin
import EPIPaperISexticOriginalCobleOldArmComplement

/-! The actual F read in the original degree-six plane frame generates
the actual entire pullback sextic ideal, on each affine old open above
any of the three original plane charts. No local associate is chosen. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev π := originalCobleGluedOldProjection K
private abbrev P := Proj (planeGrade K)
private abbrev I := (literalSexticOriginalQuotientToPlane K).ker
private abbrev U (i : Fin 3) := originalCobleCubicSquarePlaneOpen K i
private abbrev F (i : Fin 3) :=
  originalCoblePlaneHomogeneousChartCoefficient K 6 (originalCobleSexticDegreeSixNumerator K) i

private theorem initial_open_sections_equal_after_identity
    {X : Scheme.{u}} (J : X.IdealSheafData) (U W : X.Opens) (h : W ≤ U)
    (he : W = U) (f : Γ(X,U))
    (hJ : J.sections W = Ideal.span (Set.singleton (X.presheaf.map (homOfLE h).op f))) :
    J.sections U = Ideal.span (Set.singleton f) := by
  subst W
  have hk : (homOfLE h : U ⟶ U) = 𝟙 U := Subsingleton.elim _ _
  have hv : X.presheaf.map (homOfLE h).op f = f := by
    rw [hk,op_id]
    exact ConcreteCategory.congr_hom (X.presheaf.map_id (op U)) f
  exact hJ.trans (congrArg (fun x : Γ(X,U) => Ideal.span (Set.singleton x)) hv)

omit [IsAlgClosed K] in
theorem original_coble_native_sextic_coefficient_generates_original_plane_ideal
    (i : Fin 3) : (I K).sections (U K i) = Ideal.span (Set.singleton (F K i)) := by
  let O := U K i
  let _ : IsAffine O.toScheme :=
    Proj.isAffineOpen_basicOpen (planeGrade K) (planeY K i) (planeY_grade K i) Nat.zero_lt_one
  let A : O.toScheme.affineOpens := ⟨⊤,isAffineOpen_top _⟩
  exact initial_open_sections_equal_after_identity (I K) O (O.ι ''ᵁ A.val)
    (O.ι_image_le A.val) O.ι_image_top (F K i)
    (originalCoblePlaneSexticIdeal_sections_on_chart_image K i A)

theorem original_coble_actual_old_total_sextic_ideal_generated_by_F_frame
    (i : Fin 3) (V : (Y K).affineOpens) (hV : V.val ≤ (π K) ⁻¹ᵁ U K i) :
    ((I K).comap (π K)).ideal V =
      Ideal.span (Set.singleton ((π K).appLE (U K i) V.val hV (F K i))) := by
  let A : (P K).affineOpens :=
    ⟨U K i,Proj.isAffineOpen_basicOpen (planeGrade K) (planeY K i) (planeY_grade K i) Nat.zero_lt_one⟩
  let f := (π K).appLE (U K i) V.val hV
  have hA : (I K).ideal A = Ideal.span (Set.singleton (F K i)) :=
    ((I K).sections_eq_ideal A).symm.trans
      (original_coble_native_sextic_coefficient_generates_original_plane_ideal K i)
  calc
    _ = ((I K).ideal A).map f.hom :=
      EPI.ActualIdealAffineComapThin.actual_native_ideal_comap_of_le (I K) (π K) A V hV
    _ = (Ideal.span (Set.singleton (F K i))).map f.hom := congrArg (Ideal.map f.hom) hA
    _ = _ := by
      rw [Ideal.map_span]
      exact congrArg (fun S : Set Γ(Y K,V.val) => Ideal.span S)
        (Set.image_singleton (f := fun x : Γ(P K,U K i) => f.hom x) (a := F K i))

end EPIPaperISexticProj.E0AlgebraicSpecialization
