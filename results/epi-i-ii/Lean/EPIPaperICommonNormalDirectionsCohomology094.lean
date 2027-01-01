import EPIPaperICommonNormalDirectionsLogExact094
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear

/-! I, 2.6. Restriction to normal lines, its cokernel and the boundary on the individual curves. -/

namespace EPI.Incidence.NormalDirections.Tangent
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}}
open CategoryTheory.Limits
variable (K : Type u) [Field K] [X.Over (Spec (.of K))]
  {J : Type*} [Fintype J] (C : J → X.IdealSheafData)
  [HasBiproduct (branches C)]

section
/-! Paper I, Proposition 2.6. The actual second arrow of (2.2), with its closed immersion equivalences. -/
def onCurve (I : X.IdealSheafData) (n : ℕ) :
    let _ := overClosed K I
    Cohomology (normalImage I) n ≃ₗ[K] Cohomology (normal I) n := by
  let _ := overClosed K I
  let _ : I.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  exact I.subschemeι.cohomologyPushforwardBaseLinearEquiv K (normal I) n

/-- Apply the biproduct projections and then the individual closed-immersion
comparisons. All scalar operations are computed coordinatewise. -/
def normalCohomology (n : ℕ) :
    Cohomology (⨁ (branches C)) n ≃ (∀ j, Cohomology (normal (C j)) n) :=
  (cohomologyBiproductLinearEquiv K (branches C) n).toEquiv.trans
    (Equiv.piCongrRight (fun j : J => (onCurve K (C j) n).toEquiv))

theorem normalCohomology_apply (n : ℕ) (z : Cohomology (⨁ (branches C)) n) (j : J) :
    normalCohomology K C n z j =
      onCurve K (C j) n (cohomologyMapBaseLinear K X (biproduct.π (branches C) j) n z) :=
  rfl

/-- The second arrow of (2.2), with each component written on the curve. -/
def normalArrow (z : Cohomology (tangent K X) 1) (j : J) : Cohomology (normal (C j)) 1 :=
  onCurve K (C j) 1 (cohomologyMapBaseLinear K X (normalMap K (C j)) 1 z)

theorem normalArrow_apply (z : Cohomology (tangent K X) 1) :
    normalArrow K C z = normalCohomology K C 1 (cohomologyMapBaseLinear K X (normalSum K C) 1 z) := by
  funext j
  rw [normalCohomology_apply,← LinearMap.comp_apply,← cohomologyMapBaseLinear_comp, normalSum_component]
  rfl
end

section
/-! Paper I, Proposition 2.6. The image in H¹ is the kernel of the actual connecting map. -/
variable (h : (logSequence K C).ShortExact)

/-- The actual linear obstruction map on the direct sum. -/
def normalRestriction :
    Cohomology (tangent K X) 1 →ₗ[K] Cohomology (⨁ (branches C)) 1 :=
  cohomologyMapBaseLinear K X (normalSum K C) 1

def logConnecting :
    Cohomology (⨁ (branches C)) 1 →ₗ[K] Cohomology (logTangent K C) 2 :=
  cohomologyδBaseLinear K X h 1 2 rfl

/-- Apply the connecting morphism to classes supplied on the individual curves. -/
def logBoundary (z : ∀ j, Cohomology (normal (C j)) 1) :
    Cohomology (logTangent K C) 2 :=
  logConnecting K C h ((normalCohomology K C 1).symm z)

include h

omit [Fintype J] in
theorem exact_ambient :
    Function.Exact (normalRestriction K C) (logConnecting K C h) :=
  exact_cohomologyMapBaseLinear_cohomologyδBaseLinear K X h 1

theorem exact_log :
    Function.Exact (normalArrow K C) (logBoundary K C h) := by
  let e := normalCohomology K C 1
  intro z
  refine (exact_ambient K C h (e.symm z)).trans ?_
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v, (normalArrow_apply K C v).trans
      ((congrArg e hv).trans (e.apply_symm_apply z))⟩
  · rintro ⟨v,rfl⟩
    rw [normalArrow_apply]
    exact ⟨v,(e.symm_apply_apply (normalRestriction K C v)).symm⟩

omit [Fintype J] in
theorem logConnecting_surjective (h₂ : Subsingleton (Cohomology (tangent K X) 2)) :
    Function.Surjective (logConnecting K C h) := by
  intro y
  obtain ⟨z,hz⟩ := cohomologyδ_surjective h 1 2 rfl h₂ y
  exact ⟨z,(cohomologyδBaseLinear_apply K X h 1 2 rfl z).trans hz⟩

theorem logBoundary_surjective (h₂ : Subsingleton (Cohomology (tangent K X) 2)) :
    Function.Surjective (logBoundary K C h) :=
  (logConnecting_surjective K C h h₂).comp (normalCohomology K C 1).symm.surjective

omit [Fintype J] in
theorem range_normalRestriction : LinearMap.range (normalRestriction K C) =
    LinearMap.ker (logConnecting K C h) := by
  ext z
  exact (exact_ambient K C h z).symm
end

section
/-! Paper I, Proposition 2.6. Cokernel and the criterion on the full marked slice. -/
variable (h : (logSequence K C).ShortExact)
  (h₂ : Subsingleton (Cohomology (tangent K X) 2))

/-- The cokernel is computed in the linear model before identifying the
individual summands with their cohomology on the curves. -/
def obstructionIso :
    (Cohomology (⨁ (branches C)) 1 ⧸ LinearMap.range (normalRestriction K C)) ≃ₗ[K]
      Cohomology (logTangent K C) 2 :=
  (Submodule.quotEquivOfEq _ _ (range_normalRestriction K C h)).trans
    (LinearMap.quotKerEquivOfSurjective _ (logConnecting_surjective K C h h₂))

omit [Fintype J] in
theorem obstructionIso_apply (z : Cohomology (⨁ (branches C)) 1) :
    obstructionIso K C h h₂ (Submodule.Quotient.mk z) = logConnecting K C h z :=
  rfl

include h h₂ in
theorem normalArrow_surjective_iff :
    Function.Surjective (normalArrow K C) ↔
      Subsingleton (Cohomology (logTangent K C) 2) := by
  constructor
  · intro s
    have zero : ∀ y, y = (0 : Cohomology (logTangent K C) 2) := by
      intro y
      obtain ⟨z,rfl⟩ := logBoundary_surjective K C h h₂ y
      exact (exact_log K C h z).mpr (s z)
    exact ⟨fun a b => (zero a).trans (zero b).symm⟩
  · intro t z
    exact (exact_log K C h z).mp (Subsingleton.elim _ _)

variable {V : Type*} (κ : V → Cohomology (tangent K X) 1)

include h h₂ in
theorem ks_surjective_iff (s : Function.Surjective κ) :
    Function.Surjective (normalArrow K C ∘ κ) ↔
      Subsingleton (Cohomology (logTangent K C) 2) := by
  rw [← normalArrow_surjective_iff K C h h₂]
  exact ⟨fun p => Function.Surjective.of_comp p,fun p => p.comp s⟩

include h₂ in
/-- On an SNC divisor of effective Cartier curves the only surface cohomology
hypothesis left in this criterion is the vanishing for the ordinary tangent. -/
theorem log_cartier_criterion [LocallyOfFinitePresentation (X ↘ Spec (.of K))]
    (d : ∀ j, (C j).IsEffectiveCartier) (c : ∀ x, CrossingsAt K C x)
    (s : Function.Surjective κ) :
    Function.Surjective (normalArrow K C ∘ κ) ↔
      Subsingleton (Cohomology (logTangent K C) 2) :=
  ks_surjective_iff K C (log_cartier K C d c).1 h₂ κ s
end

end
end EPI.Incidence.NormalDirections.Tangent
