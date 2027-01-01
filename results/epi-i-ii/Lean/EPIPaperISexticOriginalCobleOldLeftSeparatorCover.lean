import EPICobleNativeSeparatorPrimeCover
import EPIPaperISexticOriginalCobleAffineCenterMarkedCut

/-! The actual inverse image of the separator's basic open is covered
by the two actual scaled generators at the same original mark. Retain
the ring-theoretic cut data consumed by local Cartier and isolation. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees
open EPIOneMarkedRees
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev J := OriginalCobleOldCoordinateCenter K
private abbrev p (i : Fin 10) := originalCobleAffineOrderedMark K i
private abbrev πL := actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)

private theorem oldLeft_proj_baseCut (s : Poly₂ K) :
    (πL K) ⁻¹ᵁ PrimeSpectrum.basicOpen s =
      Proj.basicOpen (reesAlgebra.grade (J K)) (algebraMap (Poly₂ K) (reesAlgebra (J K)) s) := by
  let G := reesAlgebra.grade (J K)
  let e := (reesAlgebra.gradeZeroEquiv (J K)).toRingHom
  let E : CommRingCat.of (Poly₂ K) ⟶ CommRingCat.of (G 0) :=
    @CommRingCat.ofHom (Poly₂ K) (G 0)
      (inferInstance : CommRing (Poly₂ K)) (inferInstance : CommRing (G 0)) e
  let a := Proj.toSpecZero G
  have h0 : ((e s : G 0) : reesAlgebra (J K)) = algebraMap (Poly₂ K) (reesAlgebra (J K)) s := by
    exact (congrArg (fun x : G 0 => (x : reesAlgebra (J K)))
      (reesAlgebra.gradeZeroEquiv_apply (J K) s)).trans
      (SetLike.GradeZero.coe_algebraMap G s)
  change (a ≫ Spec.map E) ⁻¹ᵁ PrimeSpectrum.basicOpen s = _
  calc
    _ = a ⁻¹ᵁ ((Spec.map E) ⁻¹ᵁ PrimeSpectrum.basicOpen s) :=
      Scheme.Hom.comp_preimage a (Spec.map E) (PrimeSpectrum.basicOpen s)
    _ = a ⁻¹ᵁ PrimeSpectrum.basicOpen (e s) :=
      congrArg (fun O => a ⁻¹ᵁ O) (SpecMap_preimage_basicOpen E s)
    _ = Proj.basicOpen G ((e s : G 0) : reesAlgebra (J K)) :=
      Proj.toSpecZero_preimage_basicOpen G (e s)
    _ = _ := congrArg (Proj.basicOpen G) h0

theorem originalCobleOldLeft_marked_separator_cover (i : Fin 10) :
    ∃ s : Poly₂ K, s ≠ 0 ∧ IsCoprime (markedIdeal (p K i)) (Ideal.span (Set.singleton s)) ∧
      (∀ k : Fin 10, k ≠ i → s ∈ markedIdeal (p K k)) ∧
      (J K).map (algebraMap (Poly₂ K) (Localization.Away s)) =
        (markedIdeal (p K i)).map (algebraMap (Poly₂ K) (Localization.Away s)) ∧
      ∃ t : Fin 2 → actualReesIndex (J K),
        (∀ j, (t j).val = s*markedGenerator (p K i) j) ∧
        (πL K) ⁻¹ᵁ PrimeSpectrum.basicOpen s ≤
          ⨆ j : Fin 2, Proj.basicOpen (reesAlgebra.grade (J K)) (actualReesMonomial (J K) (t j)) := by
  obtain ⟨s,hs,hKeep,hCut,hI,hIndices⟩ := originalCobleAffineCenter_marked_cut_and_indices K i
  obtain ⟨t₀,t₁,h₀,h₁⟩ := hIndices (0 : K)
  let g := markedGenerator (p K i)
  let t : Fin 2 → actualReesIndex (J K) := Fin.cases t₀ (fun _ => t₁)
  have ht₀ : t₀.val = s*g 0 := by
    simpa only [map_zero,zero_mul,add_zero] using h₀
  have ht (j : Fin 2) : (t j).val = s*g j := by
    refine Fin.cases (motive := fun k => (t k).val = s*g k) ht₀ (fun k => ?_) j
    have hk : k = 0 := (show ∀ r : Fin 1, r = 0 from by decide) k
    subst k
    exact h₁
  have hJP : J K ≤ markedIdeal (p K i) := iInf_le (fun k => markedIdeal (p K k)) i
  have hScale (r : Poly₂ K) (hr : r ∈ markedIdeal (p K i)) : s*r ∈ J K := by
    apply Ideal.mem_iInf.mpr
    intro k
    by_cases hk : k = i
    · subst k
      exact Ideal.mul_mem_left _ s hr
    · rw [mul_comm s r]
      exact Ideal.mul_mem_left (markedIdeal (p K k)) r (hCut k hk)
  refine ⟨s,hs,hKeep,hCut,hI,t,ht,?_⟩
  rw [oldLeft_proj_baseCut]
  exact EPI.CobleNativeSeparatorPrimeCover.scaled_charts_cover_on_base_cut
    (J K) (markedIdeal (p K i)) g s t hJP rfl hScale ht

end EPIPaperISexticProj.E0AlgebraicSpecialization
