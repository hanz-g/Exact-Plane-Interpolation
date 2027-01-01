import BiranIIOriginalMovingDirectionProjectivePlaneFirstChart
import EPIPaperIOriginalLabelledPointDisjointness

/-! Across distinct original proper labels, actual near marks over them
cannot coincide. Combine the actual within-label injection with the exact
original X0 coordinate readback, preserving the original B and its marks. -/
namespace BiranII.OriginalMovingDirectionGlobalNearDisjointness
open AlgebraicGeometry CategoryTheory TopologicalSpace
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.OriginalLabelledPointDisjointness
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] {ι : Type w}
attribute [local instance] MvPolynomial.gradedAlgebra

/-- On the actual global first blowup, original near marks over distinct
proper centres are distinct, and the already injective three ordered
marks at each original centre form a single injective roster. -/
theorem actual_original_global_near_roster_injective
    (p : ι → k × k) (hp : Function.Injective p)
    {J : Type z} (label : J → ι) (hLabel : Function.Injective label)
    (m : J → Fin 3 → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (hOver : ∀ j i, m j i ≫ (originalFiniteProjectiveCenter p).blowupToBase =
      originalPointX₀ (p (label j)).1 (p (label j)).2)
    (hWithin : ∀ j, Function.Injective (fun i : Fin 3 => m j i (⊥ : PrimeSpectrum k))) :
    Function.Injective (fun a : J × Fin 3 => m a.1 a.2 (⊥ : PrimeSpectrum k)) := by
  rintro ⟨j,i⟩ ⟨r,b⟩ h
  let β := (originalFiniteProjectiveCenter p).blowupToBase
  have hPoint (a : J) (v : Fin 3) :
      β (m a v (⊥ : PrimeSpectrum k)) =
        originalPointX₀ (p (label a)).1 (p (label a)).2 (⊥ : PrimeSpectrum k) :=
    (Scheme.Hom.comp_apply _ _ _).symm.trans
      (congrArg (fun f => f (⊥ : PrimeSpectrum k)) (hOver a v))
  have he : p (label j) = p (label r) :=
    original_point_eq_forces_coordinates _ _ _ _ (⊥ : PrimeSpectrum k) (⊥ : PrimeSpectrum k)
      ((hPoint j i).symm.trans ((congrArg β h).trans (hPoint r b)))
  have hj : j = r := hLabel (hp he)
  subst r
  exact Prod.ext rfl (hWithin j h)

/-- Pairwise disjoint actual closed ideal-sheaf supports, for precisely
that entire near roster on the original first weighted family. -/
theorem actual_original_global_near_roster_disjoint_support
    (p : ι → k × k) (hp : Function.Injective p)
    {J : Type z} (label : J → ι) (hLabel : Function.Injective label)
    (m : J → Fin 3 → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (hOver : ∀ j i, m j i ≫ (originalFiniteProjectiveCenter p).blowupToBase =
      originalPointX₀ (p (label j)).1 (p (label j)).2)
    (hWithin : ∀ j, Function.Injective (fun i : Fin 3 => m j i (⊥ : PrimeSpectrum k)))
    (hClosed : ∀ j i, IsClosedImmersion (m j i)) :
    Pairwise (fun a b : J × Fin 3 => Disjoint (m a.1 a.2).ker.support
      (m b.1 b.2).ker.support) := by
  have hInjective := actual_original_global_near_roster_injective p hp label hLabel m hOver hWithin
  let B := (originalFiniteProjectiveCenter p).blowup
  have hSupport (a : J × Fin 3) :
      ((m a.1 a.2).ker.support : Set B) = Set.range (m a.1 a.2) := by
    let q := m a.1 a.2
    let _ : IsClosedImmersion q := hClosed a.1 a.2
    let _ : QuasiCompact q := by
      constructor
      intro V _ _
      exact (Set.toFinite (q ⁻¹' V : Set (PrimeSpectrum k))).isCompact
    change (q.ker.support : Set B) = Set.range q
    rw [Scheme.Hom.support_ker q,q.isClosedEmbedding.isClosed_range.closure_eq]
  let _ : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  intro a b hab
  apply disjoint_iff_inf_le.mpr
  intro z hz
  change (z ∈ (m a.1 a.2).ker.support ∧ z ∈ (m b.1 b.2).ker.support) at hz
  have ha : z ∈ Set.range (m a.1 a.2) := hSupport a ▸ hz.1
  have hb : z ∈ Set.range (m b.1 b.2) := hSupport b ▸ hz.2
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  have hx0 : x = (⊥ : PrimeSpectrum k) := Subsingleton.elim _ _
  have hy0 : y = (⊥ : PrimeSpectrum k) := Subsingleton.elim _ _
  rw [hx0] at hx
  rw [hy0] at hy
  exact False.elim (hab (hInjective (hx.trans hy.symm)))

end
end BiranII.OriginalMovingDirectionGlobalNearDisjointness
