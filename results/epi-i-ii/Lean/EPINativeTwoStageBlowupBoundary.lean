import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! Actual comap centre support and the two commuting scheme
maps, with opaque native arrows. No dependent blowup construction
is unfolded in the support calculation. The literal comap ideals
and inverse-image open determine the whole marked complement. -/
namespace EPI.NativeTwoStageBlowupBoundary
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

/-- Membership in the genuine complement of a comapped ideal's
support is precisely membership after the actual scheme map. -/
theorem actual_native_ideal_comap_support_notMem
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (I : Y.IdealSheafData) (I' : X.IdealSheafData) (hI : I' = I.comap f)
    (x : X) :
    x ∉ I'.support ↔ f x ∉ I.support := by
  have hOpen : I'.support.compl = f ⁻¹ᵁ I.support.compl :=
    (congrArg (fun T : X.IdealSheafData => T.support.compl) hI).trans
      (compl_support_comap I f)
  change x ∈ I'.support.compl ↔ x ∈ f ⁻¹ᵁ I.support.compl
  exact iff_of_eq (congrArg (fun V : X.Opens => x ∈ V) hOpen)

/-- With the actual two commuting scheme maps and literal centre
comaps, both centre complements and the open pull back exactly
at each point. These arrows will be the actual native blowup
maps, which need not be unfolded here. -/
theorem actual_native_two_stage_marked_map_boundary
    {P P' Y Y' X X' : Scheme.{u}}
    (ρ : P' ⟶ P) (b : Y' ⟶ Y) (c : X' ⟶ X)
    (π : Y ⟶ P) (π' : Y' ⟶ P') (γ : X ⟶ Y) (γ' : X' ⟶ Y')
    (hb : b ≫ π = π' ≫ ρ) (hc : c ≫ γ = γ' ≫ b)
    (I : P.IdealSheafData) (I' : P'.IdealSheafData) (hI : I' = I.comap ρ)
    (J : Y.IdealSheafData) (J' : Y'.IdealSheafData) (hJ : J' = J.comap b)
    (U : P.Opens) (U' : P'.Opens) (hU : U' = ρ ⁻¹ᵁ U) (z : X') :
    (γ' z ∉ J'.support ∧ (γ' ≫ π') z ∉ I'.support ∧ (γ' ≫ π') z ∈ U') ↔
      (γ (c z) ∉ J.support ∧ (γ ≫ π) (c z) ∉ I.support ∧ (γ ≫ π) (c z) ∈ U) := by
  have hz₂ : γ (c z) = b (γ' z) :=
    congrArg (fun t : X' ⟶ Y => t z) hc
  have hz₁ : (γ ≫ π) (c z) = ρ ((γ' ≫ π') z) :=
    (congrArg (fun t : Y => π t) hz₂).trans
      (congrArg (fun t : Y' ⟶ P => t (γ' z)) hb)
  have hJNot : γ' z ∉ J'.support ↔ γ (c z) ∉ J.support :=
    (actual_native_ideal_comap_support_notMem b J J' hJ (γ' z)).trans
      (iff_of_eq (congrArg (fun t : Y => t ∉ J.support) hz₂.symm))
  have hINot : (γ' ≫ π') z ∉ I'.support ↔ (γ ≫ π) (c z) ∉ I.support :=
    (actual_native_ideal_comap_support_notMem ρ I I' hI ((γ' ≫ π') z)).trans
      (iff_of_eq (congrArg (fun t : P => t ∉ I.support) hz₁.symm))
  have hUMem : (γ' ≫ π') z ∈ U' ↔ ρ ((γ' ≫ π') z) ∈ U :=
    iff_of_eq (congrArg (fun V : P'.Opens => (γ' ≫ π') z ∈ V) hU)
  have hURead : (γ' ≫ π') z ∈ U' ↔ (γ ≫ π) (c z) ∈ U :=
    hUMem.trans (iff_of_eq (congrArg (fun t : P => t ∈ U) hz₁.symm))
  exact and_congr hJNot (and_congr hINot hURead)

end
end EPI.NativeTwoStageBlowupBoundary
