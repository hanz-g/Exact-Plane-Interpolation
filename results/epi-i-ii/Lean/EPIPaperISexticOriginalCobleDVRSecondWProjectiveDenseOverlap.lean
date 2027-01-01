import EPIPaperISexticOriginalCobleDVRSecondGlobalWIntegral
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! Scheme morphisms from a genuine overlap of the original W charts to
the binary target are determined by one nonempty actual affine open of
that overlap. This safely reduces the Euler comparison to the physical
conductor-complement ring, and does not use pointwise equality. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v

theorem originalCobleDVRSecondW_actual_projective_overlap_ext
    {X Y T : Scheme.{u}} (a : X ⟶ W K v) (b : Y ⟶ W K v)
    [IsOpenImmersion a] [IsOpenImmersion b]
    (i : T ⟶ pullback a b) [IsOpenImmersion i] [Nonempty T]
    (f : X ⟶ standardBinaryProj K) (g : Y ⟶ standardBinaryProj K)
    (h : i ≫ pullback.fst a b ≫ f = i ≫ pullback.snd a b ≫ g) :
    pullback.fst a b ≫ f = pullback.snd a b ≫ g := by
  let A := pullback a b
  let _ : Nonempty A := Nonempty.map i inferInstance
  let _ : IsIntegral (W K v) := originalCobleDVRSecondGlobalW_isIntegral K v
  let _ : IsOpenImmersion (pullback.fst a b) := inferInstance
  let _ : IsOpenImmersion (pullback.fst a b ≫ a) := IsOpenImmersion.comp _ _
  let _ : IsIntegral A := isIntegral_of_isOpenImmersion (pullback.fst a b ≫ a)
  have hd : Dense (Set.range (i : T → A)) :=
    (IsOpenImmersion.isOpen_range i).dense (Set.range_nonempty i)
  let _ : IsDominant i := (isDominant_iff i).mpr hd
  exact ext_of_isDominant i h

end EPIPaperISexticProj.E0AlgebraicSpecialization
