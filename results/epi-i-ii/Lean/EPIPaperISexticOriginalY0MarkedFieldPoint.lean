import EPIPaperISexticOriginalY0MarkedStalkTransport
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! The actual K-valued arrow at a transported E₀ mark and its image of the
field's unique prime. Global closedness in this thin interface needs the
Jacobson property of the actual Proj (or the separate section argument). -/
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev markParameter (i : ActualE0PairIndex) : K :=
  EPI.Roster.embed K (EPI.Roster.model.left i)

private theorem markParameter_unit (i : ActualE0PairIndex) : IsUnit (markParameter K i) :=
  EPI.Roster.model.left_unit (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i

def originalY0MarkedAffineRead (i : ActualE0PairIndex) : AffineImageRing K →+* K :=
  actualAffineImageParamRead K (markParameter K i) (markParameter_unit K i)

theorem originalY0MarkedAffineRead_surjective (i : ActualE0PairIndex) :
    Function.Surjective (originalY0MarkedAffineRead K i) := by
  intro c
  exact ⟨algebraMap K (AffineImageRing K) c,
    actualAffineImageParamRead_scalar K (markParameter K i) (markParameter_unit K i) c⟩

def originalY0MarkedFieldPoint (i : ActualE0PairIndex) :
    Spec (CommRingCat.of K) ⟶ LiteralSexticQuotientProj K :=
  Spec.map (CommRingCat.ofHom (originalY0MarkedAffineRead K i)) ≫ originalY0SpecInclusion K

def originalY0FieldOrigin : Spec (CommRingCat.of K) :=
  (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)

theorem originalY0MarkedFieldPoint_read (i : ActualE0PairIndex) :
    originalY0MarkedFieldPoint K i (originalY0FieldOrigin K) = originalY0MarkedPoint K i := by
  have h : (Spec.map (CommRingCat.ofHom (originalY0MarkedAffineRead K i)))
      (originalY0FieldOrigin K) = imagePoint K i := by
    apply PrimeSpectrum.ext
    change Ideal.comap (originalY0MarkedAffineRead K i) (⊥ : Ideal K) = (imagePoint K i).asIdeal
    exact (RingHom.ker_eq_comap_bot (originalY0MarkedAffineRead K i)).symm.trans
      (imagePoint_asIdeal K i).symm
  change (Spec.map (CommRingCat.ofHom (originalY0MarkedAffineRead K i)) ≫
      originalY0SpecInclusion K) (originalY0FieldOrigin K) =
    originalY0SpecInclusion K (imagePoint K i)
  rw [Scheme.Hom.comp_apply]
  exact congrArg (originalY0SpecInclusion K) h

theorem originalY0MarkedFieldPoint_lft (i : ActualE0PairIndex) :
    LocallyOfFiniteType (originalY0MarkedFieldPoint K i) := by
  let e := CommRingCat.ofHom (originalY0MarkedAffineRead K i)
  let : IsClosedImmersion (Spec.map e) :=
    IsClosedImmersion.spec_of_surjective e (originalY0MarkedAffineRead_surjective K i)
  change LocallyOfFiniteType (Spec.map e ≫ originalY0SpecInclusion K)
  infer_instance

theorem originalY0MarkedPoint_closed [JacobsonSpace (LiteralSexticQuotientProj K)]
    (i : ActualE0PairIndex) : IsClosed ({originalY0MarkedPoint K i} :
      Set (LiteralSexticQuotientProj K)) := by
  let : LocallyOfFiniteType (originalY0MarkedFieldPoint K i) :=
    originalY0MarkedFieldPoint_lft K i
  have h₀ : IsClosed ({originalY0FieldOrigin K} : Set (Spec (CommRingCat.of K))) := by
    change IsClosed ({(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)} : Set (PrimeSpectrum K))
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal
      (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)).mpr Ideal.bot_isMaximal
  have h := (originalY0MarkedFieldPoint K i).closedPoints_subset_preimage_closedPoints h₀
  change IsClosed ({originalY0MarkedFieldPoint K i (originalY0FieldOrigin K)} :
    Set (LiteralSexticQuotientProj K)) at h
  simpa only [originalY0MarkedFieldPoint_read] using h

end EPIPaperISexticProj.E0AlgebraicSpecialization
