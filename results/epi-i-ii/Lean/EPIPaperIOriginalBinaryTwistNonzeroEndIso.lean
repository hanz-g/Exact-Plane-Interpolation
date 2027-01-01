import EPIPaperISexticProjectiveCover
import EPIPaperISexticOriginalSourceGenericPoint
import EPIPaperISexticOriginalSourceStandardCharts
import EPIThinProjTwistLocalFrame
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! Native original binary Proj: its global functions form a field, and
a nonzero endomorphism of its literal integer twist is invertible.
These are the actual geometric inputs to the lifted-pencil comparison
of the two short exact normal/Euler extensions in Lemma 2.4. -/
noncomputable section
namespace EPIPaperI.OriginalBinaryTwistNonzeroEndIso
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u

abbrev J (K : Type u) [Field K] := Proj (EPIPaperISexticProj.grade K)
abbrev L (K : Type u) [Field K] (n : ℤ) : (J K).Modules :=
  Proj.twistingSheaf (EPIPaperISexticProj.grade K) n

theorem original_binary_proj_global_functions_isField (K : Type u) [Field K] :
    IsField Γ(J K,⊤) := by
  let G := EPIPaperISexticProj.grade K
  have hCoeff : Function.Surjective (algebraMap K (G 0)) := by
    intro x
    have hmem : x.val ∈ (1 : Submodule K (MvPolynomial (Fin 2) K)) :=
      (MvPolynomial.homogeneousSubmodule_zero (σ := Fin 2) (R := K)) ▸ x.property
    obtain ⟨r,hr⟩ := Submodule.mem_one.mp hmem
    exact ⟨r,Subtype.ext ((SetLike.GradeZero.coe_algebraMap G r).trans hr)⟩
  have : Algebra.IsIntegral K (G 0) := Algebra.isIntegral_of_surjective hCoeff
  let _ : IsProper (Proj.toSpecCoeff (R := K) G) := inferInstance
  let _ : IsIntegral (Proj G) := EPIPaperISexticProj.literalSexticOriginalSource_isIntegral K
  exact AlgebraicGeometry.isField_of_universallyClosed K (Proj.toSpecCoeff (R := K) G)

theorem original_binary_twist_isInvertible (K : Type u) [Field K] (n : ℤ) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (J K) (L K n) := by
  let G := EPIPaperISexticProj.grade K
  let W (i : ULift.{u} (Fin 2)) : (J K).Opens :=
    Proj.basicOpen G (MvPolynomial.X i.down)
  have hCoverSmall : (⨆ i : Fin 2, Proj.basicOpen G (MvPolynomial.X i)) = ⊤ :=
    EPIPaperISexticProj.literalOriginalSource_standardCover K
  have hCover : (⨆ i, W i) = ⊤ := by
    apply top_unique
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hCoverSmall.ge hx)
    exact Opens.mem_iSup.mpr ⟨ULift.up i,hi⟩
  have hFrames (i : ULift.{u} (Fin 2)) :
      Nonempty ((SheafOfModules.unit (W i).toScheme.ringCatSheaf : (W i).toScheme.Modules) ≅
        (L K n).restrict (W i).ι) := by
    exact ⟨Proj.twistingSheaf.epiThinChartIso (𝒜 := G) n (MvPolynomial.X i.down)
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K i.down))⟩
  exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover
    (X := J K) (M := L K n)).2 ⟨ULift.{u} (Fin 2),W,IsOpenCover.mk hCover,hFrames⟩

theorem original_binary_twist_endomorphism_isIso_of_ne_zero (K : Type u) [Field K]
    (n : ℤ) (f : L K n ⟶ L K n) (hf : f ≠ 0) : IsIso f := by
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (J K) (L K n) :=
    original_binary_twist_isInvertible K n
  exact Scheme.Modules.Hom.isIso_of_ne_zero_of_isField_of_isInvertible
    f (original_binary_proj_global_functions_isField K) hf

end EPIPaperI.OriginalBinaryTwistNonzeroEndIso
