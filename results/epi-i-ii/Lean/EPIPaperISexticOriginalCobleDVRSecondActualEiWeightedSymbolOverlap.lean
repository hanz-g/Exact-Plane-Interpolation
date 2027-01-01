import EPIPaperISexticOriginalCobleDVRSecondActualEiWeightedGeneratorOverlap
import EPIPaperICobleWeightedCommonPairRepresentative

/-! Actual common-chart weighted symbol transport on the original
marked whole E_i: the scalar equation is in the literal structure
sections on the common E_i open. All four factors come from the
two real principal ideal restrictions. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWeightedAssociatedGradedIndependence
open EPIPaperI.CobleWeightedActualCoefficientClasses
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev C (i : Fin 10) := OriginalCobleActualEiWeightedChart K v i
private abbrev W (i : Fin 10) (r : C K v i) := originalCobleActualEiWeightedChartOpen K v i r

def originalCobleActualEiWeightedResidueRead (i : Fin 10) (r : C K v i) :
    Γ(Y K v,r.A.val) →+* Γ(E K i,W K v i r) :=
  r.residue.toRingHom.comp (Ideal.Quotient.mk (pairIdeal r.radius r.oldEquation))

theorem original_coble_actual_Ei_weighted_residue_read_restrict
    (i : Fin 10) (r s : C K v i) (h : r.A.val ≤ s.A.val) (b : Γ(Y K v,s.A.val)) :
    originalCobleActualEiWeightedResidueRead K v i r ((Y K v).presheaf.map (homOfLE h).op b) =
      (E K i).presheaf.map (originalCobleActualEiWeightedChartOpenHom K v i r s h).op
        (originalCobleActualEiWeightedResidueRead K v i s b) :=
  original_coble_actual_Ei_residue_restrict K v i r s h b

theorem original_coble_actual_Ei_weighted_symbol_on_common_chart
    (i : Fin 10) (r s₀ s₁ : C K v i)
    (h₀ : r.A.val ≤ s₀.A.val) (h₁ : r.A.val ≤ s₁.A.val)
    (a₀ : Γ(Y K v,s₀.A.val)) (a₁ : Γ(Y K v,s₁.A.val))
    (kappa : Γ(Y K v,r.A.val))
    (hRel : (Y K v).presheaf.map (homOfLE h₀).op a₀ =
      kappa * (Y K v).presheaf.map (homOfLE h₁).op a₁)
    (l : ℕ) (c₀ : ℕ → Γ(Y K v,s₀.A.val)) (c₁ : ℕ → Γ(Y K v,s₁.A.val))
    (hc₀ : a₀ - homogeneousWeightLift s₀.radius s₀.oldEquation l c₀ ∈
      weightIdeal s₀.radius s₀.oldEquation (l+1))
    (hc₁ : a₁ - homogeneousWeightLift s₁.radius s₁.oldEquation l c₁ ∈
      weightIdeal s₁.radius s₁.oldEquation (l+1)) :
    ∃ alpha₀ gamma₀ alpha₁ gamma₁ : Γ(Y K v,r.A.val),
      IsUnit alpha₀ ∧ IsUnit gamma₀ ∧ IsUnit alpha₁ ∧ IsUnit gamma₁ ∧
      (Y K v).presheaf.map (homOfLE h₀).op s₀.radius = alpha₀*r.radius ∧
      (Y K v).presheaf.map (homOfLE h₀).op s₀.oldEquation = gamma₀*r.oldEquation ∧
      (Y K v).presheaf.map (homOfLE h₁).op s₁.radius = alpha₁*r.radius ∧
      (Y K v).presheaf.map (homOfLE h₁).op s₁.oldEquation = gamma₁*r.oldEquation ∧
      ∀ k : ℕ, 2*k ≤ l →
        originalCobleActualEiWeightedResidueRead K v i r (alpha₀^(l-2*k)*gamma₀^k) *
          (E K i).presheaf.map (originalCobleActualEiWeightedChartOpenHom K v i r s₀ h₀).op
            (originalCobleActualEiWeightedResidueRead K v i s₀ (c₀ k)) =
        originalCobleActualEiWeightedResidueRead K v i r kappa *
          (originalCobleActualEiWeightedResidueRead K v i r (alpha₁^(l-2*k)*gamma₁^k) *
          (E K i).presheaf.map (originalCobleActualEiWeightedChartOpenHom K v i r s₁ h₁).op
            (originalCobleActualEiWeightedResidueRead K v i s₁ (c₁ k))) := by
  obtain ⟨alpha₀,gamma₀,ha₀,hg₀,hu₀,hv₀⟩ :=
    original_coble_actual_Ei_weighted_restriction_generators_are_unit_multiples K v i r s₀ h₀
  obtain ⟨alpha₁,gamma₁,ha₁,hg₁,hu₁,hv₁⟩ :=
    original_coble_actual_Ei_weighted_restriction_generators_are_unit_multiples K v i r s₁ h₁
  let f := ((Y K v).presheaf.map (homOfLE h₀).op).hom
  let g := ((Y K v).presheaf.map (homOfLE h₁).op).hom
  let rho := originalCobleActualEiWeightedResidueRead K v i r
  let c := fun k : ℕ => alpha₀^(l-2*k)*gamma₀^k*f (c₀ k)
  let d := fun k : ℕ => alpha₁^(l-2*k)*gamma₁^k*g (c₁ k)
  have hC : f a₀ - homogeneousWeightLift r.radius r.oldEquation l c ∈
      weightIdeal r.radius r.oldEquation (l+1) :=
    weight_representative_map_to_common_pair f s₀.radius s₀.oldEquation a₀ r.radius r.oldEquation
      alpha₀ gamma₀ ha₀ hg₀ hu₀ hv₀ l c₀ hc₀
  have hD : g a₁ - homogeneousWeightLift r.radius r.oldEquation l d ∈
      weightIdeal r.radius r.oldEquation (l+1) :=
    weight_representative_map_to_common_pair g s₁.radius s₁.oldEquation a₁ r.radius r.oldEquation
      alpha₁ gamma₁ ha₁ hg₁ hu₁ hv₁ l c₁ hc₁
  refine ⟨alpha₀,gamma₀,alpha₁,gamma₁,ha₀,hg₀,ha₁,hg₁,hu₀,hv₀,hu₁,hv₁,?_⟩
  intro k hk
  have hCompare := weighted_common_pair_compare_representatives r.radius r.oldEquation kappa
    (f a₀) (g a₁) r.old_regular.left r.radius_mod_old_regular l c d hRel hC hD k hk
  have he : rho (c k) = rho (kappa*d k) := congrArg r.residue hCompare
  change rho ((alpha₀^(l-2*k)*gamma₀^k)*f (c₀ k)) =
    rho (kappa*((alpha₁^(l-2*k)*gamma₁^k)*g (c₁ k))) at he
  rw [map_mul rho, map_mul rho kappa, map_mul rho (alpha₁^(l-2*k)*gamma₁^k)] at he
  change rho (alpha₀^(l-2*k)*gamma₀^k) *
    originalCobleActualEiWeightedResidueRead K v i r ((Y K v).presheaf.map (homOfLE h₀).op (c₀ k)) =
    rho kappa * (rho (alpha₁^(l-2*k)*gamma₁^k) *
      originalCobleActualEiWeightedResidueRead K v i r ((Y K v).presheaf.map (homOfLE h₁).op (c₁ k))) at he
  rw [original_coble_actual_Ei_weighted_residue_read_restrict K v i r s₀ h₀,
    original_coble_actual_Ei_weighted_residue_read_restrict K v i r s₁ h₁] at he
  exact he

end EPIPaperISexticProj.E0AlgebraicSpecialization
