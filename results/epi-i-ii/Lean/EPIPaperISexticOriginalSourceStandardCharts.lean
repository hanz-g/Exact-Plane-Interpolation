import EPIPaperISexticActualAChart
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! The original source has the two degree-one charts, not the three sextic-section charts. The
zIso supplies the Z chart; the same verified degree-zero-localization API supplies the X chart. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory TopologicalSpace HomogeneousLocalization
open scoped Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

abbrev OriginalSourceStdX := Std K (Fin 2) (0 : Fin 2)

def literalOriginalSourceXCoord : OriginalSourceStdX K :=
  EPIPaperISexticChartNorm.awayXRatio (0 : Fin 2) 1

def literalOriginalSourceXWrite : K[X] →ₐ[K] OriginalSourceStdX K :=
  Polynomial.aeval (literalOriginalSourceXCoord K)

private def literalSourceXEvalPoly : Poly K →ₐ[K] K[X] :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then 1 else Polynomial.X)

private theorem literalSourceXEvalPoly_X :
    literalSourceXEvalPoly K (MvPolynomial.X (0 : Fin 2)) = 1 := by
  simp [literalSourceXEvalPoly]

private theorem literalSourceXEvalPoly_Z :
    literalSourceXEvalPoly K (MvPolynomial.X (1 : Fin 2)) = Polynomial.X :=
  (MvPolynomial.aeval_X (R := K)
    (fun i : Fin 2 => if i = 0 then (1 : K[X]) else Polynomial.X) (1 : Fin 2)).trans
      (ite_eq_right (by decide : (1 : Fin 2) ≠ 0))

private def literalSourceXRead : OriginalSourceStdX K →ₐ[K] K[X] :=
  normLift (literalSourceXEvalPoly K) (0 : Fin 2) (literalSourceXEvalPoly_X K)

private theorem literalSourceXRead_coord :
    literalSourceXRead K (literalOriginalSourceXCoord K) = Polynomial.X :=
  (normLift_ratio (literalSourceXEvalPoly K) (0 : Fin 2) 1
    (literalSourceXEvalPoly_X K)).trans (literalSourceXEvalPoly_Z K)

private theorem literalSourceXRead_write :
    (literalSourceXRead K).comp (literalOriginalSourceXWrite K) = AlgHom.id K K[X] := by
  apply Polynomial.algHom_ext
  simp only [AlgHom.comp_apply, literalOriginalSourceXWrite, Polynomial.aeval_X,
    literalSourceXRead_coord, AlgHom.id_apply]

private theorem literalSourceXWrite_comp :
    (literalOriginalSourceXWrite K).comp (literalSourceXEvalPoly K) = normMap K (0 : Fin 2) := by
  apply MvPolynomial.algHom_ext
  intro j
  rcases ((show ∀ i : Fin 2, i = 0 ∨ i = 1 from by decide) j) with rfl | rfl
  · have h := congrArg (literalOriginalSourceXWrite K) (literalSourceXEvalPoly_X K)
    change literalOriginalSourceXWrite K (literalSourceXEvalPoly K (MvPolynomial.X (0 : Fin 2))) =
      normMap K (0 : Fin 2) (MvPolynomial.X (0 : Fin 2))
    exact h.trans (by simp [normMap])
  · have h := congrArg (literalOriginalSourceXWrite K) (literalSourceXEvalPoly_Z K)
    change literalOriginalSourceXWrite K (literalSourceXEvalPoly K (MvPolynomial.X (1 : Fin 2))) =
      normMap K (0 : Fin 2) (MvPolynomial.X (1 : Fin 2))
    exact h.trans (by simp [literalOriginalSourceXWrite, literalOriginalSourceXCoord, normMap])

def literalOriginalSourceXIso : K[X] ≃ₐ[K] OriginalSourceStdX K := by
  have hinv : Function.LeftInverse (literalSourceXRead K) (literalOriginalSourceXWrite K) := by
    intro p
    change ((literalSourceXRead K).comp (literalOriginalSourceXWrite K)) p =
      (AlgHom.id K K[X]) p
    exact DFunLike.congr_fun (literalSourceXRead_write K) p
  refine AlgEquiv.ofBijective (literalOriginalSourceXWrite K) ⟨hinv.injective, ?_⟩
  intro x
  obtain ⟨p, hp⟩ := normMap_surjective K (0 : Fin 2) x
  exact ⟨literalSourceXEvalPoly K p, (DFunLike.congr_fun (literalSourceXWrite_comp K) p).trans hp⟩

theorem literalOriginalSourceXIso_X :
    literalOriginalSourceXIso K (Polynomial.X : K[X]) = literalOriginalSourceXCoord K := by
  change Polynomial.aeval (literalOriginalSourceXCoord K) (Polynomial.X : K[X]) =
    literalOriginalSourceXCoord K
  exact Polynomial.aeval_X _

def literalOriginalSourceStandardRingIso (i : Fin 2) : K[X] ≃ₐ[K] Std K (Fin 2) i := by
  refine Fin.cases (motive := fun j : Fin 2 => K[X] ≃ₐ[K] Std K (Fin 2) j)
    (literalOriginalSourceXIso K) ?_ i
  intro j
  have hj : j = 0 := (show ∀ k : Fin 1, k = 0 from by decide) j
  subst j
  change K[X] ≃ₐ[K] SrcZ K
  exact zIso K

private theorem originalSourceStd_degree (i : Fin 2) :
    MvPolynomial.X i ∈ grade K 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K i)

def literalOriginalSourceStandardInclusion (i : Fin 2) :
    Spec (CommRingCat.of (Std K (Fin 2) i)) ⟶ Proj (grade K) :=
  Proj.awayι (grade K) (MvPolynomial.X i) (originalSourceStd_degree K i) Nat.zero_lt_one

instance literalOriginalSourceStandardInclusion_isOpenImmersion (i : Fin 2) :
    IsOpenImmersion (literalOriginalSourceStandardInclusion K i) := by
  unfold literalOriginalSourceStandardInclusion
  infer_instance

/-- Same irrelevant-span computation as the plane cover and E1, now applied to the original two
variables of the source. -/
private theorem originalSource_irrelevant_le_span :
    (HomogeneousIdeal.irrelevant (grade K)).toIdeal ≤
      Ideal.span (Set.range (MvPolynomial.X : Fin 2 → Poly K)) := by
  have hspan : Ideal.span (Set.range (MvPolynomial.X : Fin 2 → Poly K)) =
      MvPolynomial.idealOfVars (Fin 2) K ^ 1 :=
    (pow_one _).symm
  intro p hp
  rw [hspan, MvPolynomial.mem_pow_idealOfVars_iff']
  simp only [HomogeneousIdeal.toIdeal_irrelevant, RingHom.mem_ker,
    GradedRing.projZeroRingHom_apply] at hp
  rw [show ((DirectSum.decompose (grade K) p 0 : grade K 0) : Poly K) =
      MvPolynomial.homogeneousComponent 0 p from MvPolynomial.decomposition.decompose'_apply p 0,
    MvPolynomial.homogeneousComponent_zero, MvPolynomial.C_eq_zero] at hp
  intro d hd
  obtain rfl : d = 0 := by
    simpa [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] using hd
  exact hp

theorem literalOriginalSource_standardCover :
    (⨆ i : Fin 2, Proj.basicOpen (grade K) (MvPolynomial.X i)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top (grade K) MvPolynomial.X (originalSource_irrelevant_le_span K)

theorem literalOriginalSourceStandard_opensRange (i : Fin 2) :
    (literalOriginalSourceStandardInclusion K i).opensRange =
      Proj.basicOpen (grade K) (MvPolynomial.X i) := by
  unfold literalOriginalSourceStandardInclusion
  rw [Proj.opensRange_awayι]

theorem literalOriginalSourceStandard_hits (p : Proj (grade K)) :
    ∃ i : Fin 2, ∃ x : Spec (CommRingCat.of (Std K (Fin 2) i)),
      literalOriginalSourceStandardInclusion K i x = p := by
  have hp : p ∈ (⨆ i : Fin 2, Proj.basicOpen (grade K) (MvPolynomial.X i)) :=
    (literalOriginalSource_standardCover K).ge (Set.mem_univ p)
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hp
  have hm : p ∈ (literalOriginalSourceStandardInclusion K i).opensRange := by
    rw [literalOriginalSourceStandard_opensRange]
    exact hi
  exact ⟨i, Scheme.Hom.mem_opensRange.mp hm⟩

end EPIPaperISexticProj
