import EPIPaperISexticOriginalCobleOldLeftSeparatorCover
import EPIPaperISexticOriginalCobleOldLeftSeparatorImage
import EPIPaperISexticOriginalCobleOldLeftMarkDispatch

/-! One actual global covering of the glued old Coble scheme by the
puncture and the twenty real separator charts. Retain exactly the cut
data used by the native local Cartier and individual fibre theorems. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory TopologicalSpace BiranII
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees
open EPIOneMarkedRees
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev J := OriginalCobleOldCoordinateCenter K
private abbrev p (i : Fin 10) := originalCobleAffineOrderedMark K i
private abbrev πL := actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)

private theorem separator_not_mem_above_mark
    (i : Fin 10) (s : Poly₂ K) (Q : Ideal (Poly₂ K)) (hQ : Q.IsPrime)
    (hP : markedIdeal (p K i) ≤ Q)
    (hKeep : IsCoprime (markedIdeal (p K i)) (Ideal.span (Set.singleton s))) : s ∉ Q := by
  intro hs
  have hSpan : Ideal.span (Set.singleton s) ≤ Q := by
    apply Ideal.span_le.mpr
    intro r hr
    exact (Set.mem_singleton_iff.mp hr).symm ▸ hs
  obtain ⟨a,ha,b,hb,hab⟩ := Ideal.isCoprime_iff_exists.mp hKeep
  have h₁ : (1 : Poly₂ K) ∈ Q :=
    (congrArg (fun r : Poly₂ K => r ∈ Q) hab).mp (add_mem (hP ha) (hSpan hb))
  exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q h₁ isUnit_one)

theorem originalCobleOld_glued_separator_atlas :
    ∃ (s : Fin 10 → Poly₂ K) (t : Fin 10 → Fin 2 → actualReesIndex (J K)),
      (∀ i, s i ≠ 0 ∧
        IsCoprime (markedIdeal (p K i)) (Ideal.span (Set.singleton (s i))) ∧
        (∀ k : Fin 10, k ≠ i → s i ∈ markedIdeal (p K k)) ∧
        (J K).map (algebraMap (Poly₂ K) (Localization.Away (s i))) =
          (markedIdeal (p K i)).map (algebraMap (Poly₂ K) (Localization.Away (s i))) ∧
        (∀ j, (t i j).val = s i * markedGenerator (p K i) j)) ∧
      originalCobleOldDensePuncture K ⊔
        (⨆ i : Fin 10, ⨆ j : Fin 2, (originalCobleOldSeparatorAffineOpen K (t i j) (s i)).val) = ⊤ := by
  classical
  choose s hs hKeep hCut hI t ht hCover using originalCobleOldLeft_marked_separator_cover K
  refine ⟨s,t,fun i => ⟨hs i,hKeep i,hCut i,hI i,ht i⟩,top_unique ?_⟩
  intro x _
  by_cases hx : x ∈ originalCobleOldDensePuncture K
  · exact Opens.mem_sup.mpr (Or.inl hx)
  · obtain ⟨y,i,hy,hMark⟩ := originalCobleOld_offPuncture_left_over_mark K x hx
    let q : PrimeSpectrum (Poly₂ K) := πL K y
    have hsQ : s i ∉ q.asIdeal := separator_not_mem_above_mark K i (s i) q.asIdeal q.isPrime
      hMark (hKeep i)
    have hyCut : y ∈ (πL K) ⁻¹ᵁ PrimeSpectrum.basicOpen (s i) :=
      (PrimeSpectrum.mem_basicOpen _ _).mpr hsQ
    obtain ⟨j,hyDj⟩ := Opens.mem_iSup.mp (hCover i hyCut)
    have hyW := originalCobleOldLeftSeparator_maps_to_actual_affine K (t i j) (s i)
      (Opens.mem_inf.mpr ⟨hyCut,hyDj⟩)
    change originalCobleOldLeftEmbedding K y ∈ (originalCobleOldSeparatorAffineOpen K (t i j) (s i)).val at hyW
    have hxW : x ∈ (originalCobleOldSeparatorAffineOpen K (t i j) (s i)).val := hy ▸ hyW
    exact Opens.mem_sup.mpr (Or.inr (Opens.mem_iSup.mpr ⟨i,Opens.mem_iSup.mpr ⟨j,hxW⟩⟩))

end EPIPaperISexticProj.E0AlgebraicSpecialization
