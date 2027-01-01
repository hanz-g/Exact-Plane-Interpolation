import EPIPaperISexticOriginalCobleOldEiOrderedContactConstant
import EPIActualFieldPointRestrictScalar
import EPIActualFieldPointOpenPullbackCoeff

/-! The two actual labelled contacts use one global native scalar
on E_i. This thin readback is deliberately independent of the
heavy native line/tensor maps: their already calibrated local
field values are passed to this exact same-point evaluator. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite
open EPI.ActualAffineRefinementCoefficientNaturality EPI.ActualFieldPointRestrictScalar
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) (b : Bool) := originalCobleGammaAOrderedContactToExceptional K (b,originalCobleFinTenOrder i)

theorem original_coble_actual_Ei_weighted_scalar_at_both_contacts
    (i : Fin 10) (c : Γ(E K i,⊤)) (U : Bool→(E K i).Opens)
    (hU : ∀ b, (⊤ : (Spec (CommRingCat.of K)).Opens)≤(p K i b)⁻¹ᵁ U b)
    (ρ s n : ∀ b, Γ(E K i,U b)) (q k : ℕ) (ell : K)
    (H C raw : Bool→K)
    (hc : ∀ b, (ρ b)*(s b*(n b)^k)=(E K i).presheaf.map (U b).leTop.op c)
    (hρ : ∀ b, actualFieldPointOpenCoeff (p K i b) (U b) (hU b) (ρ b)=raw b)
    (hs : ∀ b, actualFieldPointOpenCoeff (p K i b) (U b) (hU b) (s b)=ell*(H b^6)^q)
    (hn : ∀ b, actualFieldPointOpenCoeff (p K i b) (U b) (hU b) (n b)=(H b^6*C b^2)⁻¹) :
    ∃ c₀ : K, ∀ b, c₀=ell*(H b^6)^q*((H b^6*C b^2)⁻¹)^k*raw b := by
  let ev (b : Bool) : Γ(E K i,U b)→+*K := actualFieldPointOpenCoeff (p K i b) (U b) (hU b)
  let c₀ : K := (originalOldFibreSpecCoefficient (p K i false)).hom c
  have hTop (b : Bool) : ev b ((E K i).presheaf.map (U b).leTop.op c)=
      (originalOldFibreSpecCoefficient (p K i b)).hom c :=
    actual_field_point_global_scalar_restriction (p K i b) (U b) (hU b) c
  have hSame (b : Bool) : c₀=(originalOldFibreSpecCoefficient (p K i b)).hom c := by
    cases b
    · rfl
    · exact original_coble_actual_Ei_global_scalar_equal_at_ordered_A_contacts K i c
  refine ⟨c₀,fun b => ?_⟩
  calc
    c₀ = _ := hSame b
    _ = ev b ((E K i).presheaf.map (U b).leTop.op c) := (hTop b).symm
    _ = ev b (ρ b*(s b*(n b)^k)) := congrArg (ev b) (hc b).symm
    _ = raw b*(ell*(H b^6)^q*((H b^6*C b^2)⁻¹)^k) := by
      rw [map_mul,map_mul,map_pow,hρ b,hs b,hn b]
    _ = _ := by ring
end EPIPaperISexticProj.E0AlgebraicSpecialization
