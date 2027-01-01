import EPIPaperISexticOriginalCobleDVRSecondNativeExtendingModules
import EPIPaperISexticOriginalCobleDVRSecondActualEiWeightedSymbolOverlap
import EPIActualNativeAmbientHomCoefficientOverlap

/-! The actual total-family morphism's local weighted coefficients
satisfy the same residue transition on a common true original
E_i chart. The scalar is no longer assumed: it is the quotient of
the frames of the actual extending A and B. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualNativeAmbientHomCoefficientOverlap EPI.ActualNativeLaurentChartReadback
open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWeightedActualCoefficientClasses
open EPIPaperI.CobleWeightedAssociatedGradedIndependence
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q
private abbrev C (i : Fin 10) := OriginalCobleActualEiWeightedChart K v i
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem original_coble_extending_weighted_symbol_on_actual_Ei_common_chart
    (i : Fin 10) (d q t l : ℕ) (m : A K v t ⟶ B K v d q)
    (r s₀ s₁ : C K v i) (h₀ : r.A.val ≤ s₀.A.val) (h₁ : r.A.val ≤ s₁.A.val)
    (a₀ : O s₀.A.val.toScheme ≅ (A K v t).restrict s₀.A.val.ι)
    (a₁ : O s₁.A.val.toScheme ≅ (A K v t).restrict s₁.A.val.ι)
    (b₀ : O s₀.A.val.toScheme ≅ (B K v d q).restrict s₀.A.val.ι)
    (b₁ : O s₁.A.val.toScheme ≅ (B K v d q).restrict s₁.A.val.ι)
    (c₀ : ℕ → Γ(Y K v,s₀.A.val)) (c₁ : ℕ → Γ(Y K v,s₁.A.val))
    (hc₀ : ambientNativeHomFrameCoefficient m s₀.A.val a₀ b₀ -
      homogeneousWeightLift s₀.radius s₀.oldEquation l c₀ ∈
        weightIdeal s₀.radius s₀.oldEquation (l+1))
    (hc₁ : ambientNativeHomFrameCoefficient m s₁.A.val a₁ b₁ -
      homogeneousWeightLift s₁.radius s₁.oldEquation l c₁ ∈
        weightIdeal s₁.radius s₁.oldEquation (l+1)) :
    ∃ u w : (Γ(r.A.val.toScheme,⊤))ˣ,
      (nativeDirectSubopenFrame h₁ (A K v t) a₁).hom =
        globalSectionsSmul (O r.A.val.toScheme) (↑u : Γ(r.A.val.toScheme,⊤)) ≫
          (nativeDirectSubopenFrame h₀ (A K v t) a₀).hom ∧
      (nativeDirectSubopenFrame h₁ (B K v d q) b₁).hom =
        globalSectionsSmul (O r.A.val.toScheme) (↑w : Γ(r.A.val.toScheme,⊤)) ≫
          (nativeDirectSubopenFrame h₀ (B K v d q) b₀).hom ∧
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
        originalCobleActualEiWeightedResidueRead K v i r
          (r.A.val.topIso.hom (↑(u⁻¹*w) : Γ(r.A.val.toScheme,⊤))) *
          (originalCobleActualEiWeightedResidueRead K v i r (alpha₁^(l-2*k)*gamma₁^k) *
          (E K i).presheaf.map (originalCobleActualEiWeightedChartOpenHom K v i r s₁ h₁).op
            (originalCobleActualEiWeightedResidueRead K v i s₁ (c₁ k))) := by
  obtain ⟨u,w,hu,hw,hRel⟩ := actual_native_ambient_Hom_coefficient_overlap_unit m h₀ h₁ a₀ a₁ b₀ b₁
  exact ⟨u,w,hu,hw,original_coble_actual_Ei_weighted_symbol_on_common_chart K v i r s₀ s₁ h₀ h₁
    (ambientNativeHomFrameCoefficient m s₀.A.val a₀ b₀) (ambientNativeHomFrameCoefficient m s₁.A.val a₁ b₁)
    (r.A.val.topIso.hom (↑(u⁻¹*w) : Γ(r.A.val.toScheme,⊤))) hRel l c₀ c₁ hc₀ hc₁⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
