import EPIPaperISexticOriginalCobleWActualSameAffineVerticalFixedOpen
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory BiranII AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSignedProjPulledFrames EPI.NativeRectangularHomFrame
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K)) (d : ℕ)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev V (U : (F K v).affineOpens) (r : actualReesIndex (I K v U)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K v U r).val
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
private abbrev f := originalCobleDVRSecondGlobalWToSecond K v
private abbrev M := originalCobleDVRSecondExtendingAmbient K v d (d/6)
private abbrev L := originalCobleDVRFirstMarkedPlaneTwist K v d (2*(d/6))
private abbrev H (U : (F K v).affineOpens) (r s : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K v U r s
private abbrev Xo (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i)
private abbrev P (a : Ax.{u}) (j : Fin 2) : Cell.{u} := (a,ULift.up j)
private abbrev E (a : Ax.{u}) (j k : Fin 2) := C K v p_z (P a j)⊓C K v p_z (P a k)
private abbrev coord (j k : Fin 2) := Proj.awayToSection (grade K) (MvPolynomial.X j)
  (TauCeti.MvPolynomial.awayXRatio (R := K) j k)
attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion

private abbrev PD (p : Cell.{u}) := OriginalCobleWNativePhysicalCellFrameData K v p_z d p

/-- Literal physical nonempty vertical scalar witness with arbitrary
roster v, specialized to the original Coble arc only after the local
native proof. Both records still live in the same actual W. -/
def OriginalCobleWNativeReferenceVerticalPairWitness
    (a : Ax.{u}) (j k : Fin 2)
    (A₀ : PD K v p_z d (P a j)) (A₁ : PD K v p_z d (P a k)) : Prop :=
    ∃ (T : (W K v).Opens) (l₀ : T≤A₀.physical) (l₁ : T≤A₁.physical), (T : Set (W K v)).Nonempty ∧
      (restrictNativeFrame (B K v d) (homOfLE l₁)
        (originalCobleWNativePhysicalCellFrame K v p_z d (P a k) A₁)).hom=
        (O T.toScheme).globalSectionsSmul
          (((W K v).homOfLE (le_inf (l₀.trans A₀.inCell) (l₁.trans A₁.inCell))).appTop
            (↑(originalCobleWNamedBidegreeModelVerticalUnit K v p_z a.down j k ^ (d/6)) :
              Γ((E K v p_z a j k).toScheme,⊤)))≫
          (restrictNativeFrame (B K v d) (homOfLE l₀)
            (originalCobleWNativePhysicalCellFrame K v p_z d (P a j) A₀)).hom

theorem native_reference_vertical_pair_witness_intro
    (a : Ax.{u}) (j k : Fin 2)
    (A₀ : PD K v p_z d (P a j)) (A₁ : PD K v p_z d (P a k))
    (T : (W K v).Opens) (l₀ : T≤A₀.physical) (l₁ : T≤A₁.physical)
    (hne : (T : Set (W K v)).Nonempty)
    (hScalar :
      (restrictNativeFrame (B K v d) (homOfLE l₁)
        (originalCobleWNativePhysicalCellFrame K v p_z d (P a k) A₁)).hom=
        (O T.toScheme).globalSectionsSmul
          (((W K v).homOfLE (le_inf (l₀.trans A₀.inCell) (l₁.trans A₁.inCell))).appTop
            (↑(originalCobleWNamedBidegreeModelVerticalUnit K v p_z a.down j k ^ (d/6)) :
              Γ((E K v p_z a j k).toScheme,⊤)))≫
          (restrictNativeFrame (B K v d) (homOfLE l₀)
            (originalCobleWNativePhysicalCellFrame K v p_z d (P a j) A₀)).hom) :
    OriginalCobleWNativeReferenceVerticalPairWitness K v p_z d a j k A₀ A₁ :=
  ⟨T,l₀,l₁,hne,hScalar⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
