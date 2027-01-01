import EPIPaperISexticOriginalCobleOldLeftPunctureGeometry
import EPIPaperISexticOriginalCobleMarkedTestOpens

/-! Exact left Rees arm of the actual original Coble gluing. Its true
overlap is nonempty (the original test product is nonzero at the
zero homogeneous prime) and integral on the left, giving injective
structure restrictions without assuming the whole glued scheme integral. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.OverOriginalPlane
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenBase
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

private theorem zero_planePrime_relevant :
    ¬ HomogeneousIdeal.irrelevant (planeGrade K) ≤ (⊥ : HomogeneousIdeal (planeGrade K)) := by
  intro h
  have hX : planeY K 0 ∈ (⊥ : HomogeneousIdeal (planeGrade K)).toIdeal :=
    h (HomogeneousIdeal.mem_irrelevant_of_mem (planeGrade K) Nat.zero_lt_one (planeY_grade K 0))
  rw [HomogeneousIdeal.toIdeal_bot] at hX
  exact MvPolynomial.X_ne_zero (0 : Fin 3) (Ideal.mem_bot.mp hX)

private def planeZeroPoint : ProjectiveSpectrum (planeGrade K) :=
  ⟨⊥, by rw [HomogeneousIdeal.toIdeal_bot]; infer_instance, zero_planePrime_relevant K⟩

private theorem zeroPlane_mem_basicOpen (p : SexticPlanePoly K) (hp : p ≠ 0) :
    planeZeroPoint K ∈ Proj.basicOpen (planeGrade K) p := by
  change p ∉ (⊥ : HomogeneousIdeal (planeGrade K)).toIdeal
  rw [HomogeneousIdeal.toIdeal_bot]
  exact fun hz => hp (Ideal.mem_bot.mp hz)

variable [CharZero K] [IsAlgClosed K]

private theorem originalCobleOldBaseOverlap_nonempty :
    Nonempty (Scheme.Opens.toScheme (X := affinePlane K) (baseOverlap (originalCobleOldCenterIdeal K))) := by
  let z := planeZeroPoint K
  have hL : z ∈ originalOpen K := zeroPlane_mem_basicOpen K (planeY K 0)
    (MvPolynomial.X_ne_zero (0 : Fin 3))
  let _ : IsOpenImmersion (parameterization K) := originalX₀CoverParameterization_openImmersion (K := K)
  have hzL : z ∈ (parameterization K).opensRange := by
    rw [originalX₀CoverParameterization_range (K := K)]
    exact hL
  obtain ⟨x,hx⟩ := Scheme.Hom.mem_opensRange.mp hzL
  let p := originalPlanePunctureProduct K (Fin.succ (0 : Fin 2))
    (fun i => originalCobleMarkedPlaneCoordinate K i 0)
  have hp : p ≠ 0 := originalPlanePunctureProduct_nonzero K _
    (by decide : Fin.succ (0 : Fin 2) ≠ (0 : Fin 3)) _
  have hz : z ∈ originalCobleMarkedPlaneComplement K :=
    originalCobleMarkedTestOpen_le_complement K 0 (zeroPlane_mem_basicOpen K p hp)
  have hxU : (parameterization K) x ∈ centerComplement (originalCobleOldCenterIdeal K) := by
    rw [hx, originalCobleOldCenter_complement_eq K]
    exact hz
  exact ⟨⟨x, (Scheme.Hom.mem_preimage (parameterization K)).mpr hxU⟩⟩

theorem originalCobleOldLeftOverlap_nonempty : Nonempty (originalCobleOldLeftOverlap K) := by
  let a := originalCobleOldRosterA K
  let b := originalCobleOldRosterB K
  let I := originalCobleOldCenterIdeal K
  let f := overlapProjection a b I
  let _ : IsIso f := overlapProjection_isIso a b I rfl
  obtain ⟨x⟩ := originalCobleOldBaseOverlap_nonempty K
  exact ⟨(inv f) x⟩

theorem originalCobleOldLeftReesArm_isIntegral : IsIntegral (OriginalCobleOldLeftReesArm K) := by
  obtain ⟨x⟩ := originalCobleOldLeftOverlap_nonempty K
  let _ : Nonempty (OriginalCobleOldLeftReesArm K) := ⟨x.val⟩
  exact BiranII.nonempty_integral_proj
    (reesAlgebra.grade (coordinateCenter (originalCobleOldRosterA K) (originalCobleOldRosterB K)))

theorem originalCobleOldLeftOverlap_dense :
    Dense ((originalCobleOldLeftOverlap K) : Set (OriginalCobleOldLeftReesArm K)) := by
  let _ : IsIntegral (OriginalCobleOldLeftReesArm K) := originalCobleOldLeftReesArm_isIntegral K
  obtain ⟨x⟩ := originalCobleOldLeftOverlap_nonempty K
  exact (originalCobleOldLeftOverlap K).isOpen.dense ⟨x.val,x.property⟩

theorem originalCobleOldLeft_restrict_overlap_injective
    (V : (OriginalCobleOldLeftReesArm K).Opens) (hV : Nonempty V) :
    Function.Injective ((OriginalCobleOldLeftReesArm K).presheaf.map
      (homOfLE (inf_le_left : V ⊓ originalCobleOldLeftOverlap K ≤ V)).op) := by
  let _ : IsIntegral (OriginalCobleOldLeftReesArm K) := originalCobleOldLeftReesArm_isIntegral K
  obtain ⟨x⟩ := hV
  obtain ⟨y⟩ := originalCobleOldLeftOverlap_nonempty K
  have hNon : ((V ⊓ originalCobleOldLeftOverlap K : (OriginalCobleOldLeftReesArm K).Opens) :
      Set (OriginalCobleOldLeftReesArm K)).Nonempty :=
    nonempty_preirreducible_inter V.isOpen (originalCobleOldLeftOverlap K).isOpen
      ⟨x.val,x.property⟩ ⟨y.val,y.property⟩
  obtain ⟨z,hz⟩ := hNon
  let _ : Nonempty (V ⊓ originalCobleOldLeftOverlap K : (OriginalCobleOldLeftReesArm K).Opens) := ⟨⟨z,hz⟩⟩
  exact map_injective_of_isIntegral (OriginalCobleOldLeftReesArm K)
    (homOfLE (inf_le_left : V ⊓ originalCobleOldLeftOverlap K ≤ V))

end EPIPaperISexticProj.E0AlgebraicSpecialization
