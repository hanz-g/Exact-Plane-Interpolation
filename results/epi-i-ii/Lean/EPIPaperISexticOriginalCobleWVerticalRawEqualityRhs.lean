import EPIPaperISexticOriginalCobleWNativeVerticalTypedComponents

/-! One exact raw morphism operand of the actual vertical common-open equality. Both real physical PD cells retained; no same-affine evaluator or raw Eq telescope. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj EPIPaperISexticProj.E0AlgebraicSpecialization OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory BiranII Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSignedProjPulledFrames EPI.NativeRectangularHomFrame
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K)) (d : ℕ)
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
private abbrev P (a : Ax.{u}) (j : Fin 2) : Cell.{u} := (a,ULift.up j)
private abbrev E (a : Ax.{u}) (j k : Fin 2) := C K v p_z (P a j) ⊓ C K v p_z (P a k)
private abbrev PD (p : Cell.{u}) := OriginalCobleWNativePhysicalCellFrameData K v p_z d p

set_option maxRecDepth 1600 in
def originalVerticalRawEqualityRhs
    (a : Ax.{u}) (j k : Fin 2)
    (A₀ : PD K v p_z d (P a j)) (A₁ : PD K v p_z d (P a k))
    (T : (W K v).Opens) (l₀ : T≤A₀.physical) (l₁ : T≤A₁.physical) : O T.toScheme ⟶ (B K v d).restrict T.ι :=
  let hS : T≤E K v p_z a j k := le_inf (l₀.trans A₀.inCell) (l₁.trans A₁.inCell)
  let r : Γ(T.toScheme,⊤) := ((W K v).homOfLE hS).appTop
    (↑(originalCobleWNamedBidegreeModelVerticalUnit K v p_z a.down j k ^ (d/6)) : Γ((E K v p_z a j k).toScheme,⊤))
  let f₀ : O T.toScheme ≅ (B K v d).restrict T.ι :=
    restrictNativeFrame (B K v d) (homOfLE l₀)
      (originalCobleWNativePhysicalCellFrame K v p_z d (P a j) A₀)
  (O T.toScheme).globalSectionsSmul r ≫ f₀.hom

set_option maxRecDepth 1600 in
theorem original_Coble_W_vertical_raw_rhs_reads_typed_operand
    (a : Ax.{u}) (j k : Fin 2)
    (A₀ : PD K v p_z d (P a j)) (A₁ : PD K v p_z d (P a k))
    (T : (W K v).Opens) (l₀ : T≤A₀.physical) (l₁ : T≤A₁.physical) :
    originalVerticalRawEqualityRhs K v p_z d a j k A₀ A₁ T l₀ l₁ = (O T.toScheme).globalSectionsSmul
      (originalVerticalLiteralNativeOrderedScalar K v p_z d a j k A₀ A₁ T l₀ l₁) ≫
      (originalVerticalLiteralNativeFrame K v p_z d (P a j) A₀ T l₀).hom := by
  let M := B K v d
  let f₀ : O T.toScheme ≅ M.restrict T.ι :=
    restrictNativeFrame M (homOfLE l₀)
      (originalCobleWNativePhysicalCellFrame K v p_z d (P a j) A₀)
  let e₀ := originalVerticalLiteralNativeFrame K v p_z d (P a j) A₀ T l₀
  let hS : T≤E K v p_z a j k := le_inf (l₀.trans A₀.inCell) (l₁.trans A₁.inCell)
  let s : Γ(T.toScheme,⊤) := ((W K v).homOfLE hS).appTop
    (↑(originalCobleWNamedBidegreeModelVerticalUnit K v p_z a.down j k ^ (d/6)) : Γ((E K v p_z a j k).toScheme,⊤))
  let r := originalVerticalLiteralNativeOrderedScalar K v p_z d a j k A₀ A₁ T l₀ l₁
  have hs : r=s := original_Coble_W_vertical_typed_ordered_scalar_readback K v p_z d a j k A₀ A₁ T l₀ l₁
  have he : e₀=f₀ := original_Coble_W_vertical_typed_frame_readback K v p_z d (P a j) A₀ T l₀
  exact (congrArg (fun z : Γ(T.toScheme,⊤) => (O T.toScheme).globalSectionsSmul z ≫ f₀.hom)
    hs.symm).trans (congrArg (fun f : O T.toScheme ≅ M.restrict T.ι =>
      (O T.toScheme).globalSectionsSmul r ≫ f.hom) he.symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
