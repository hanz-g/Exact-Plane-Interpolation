import EPIStableRestrictionImage

/-! Which central sections come from actual sections over the entire power series ring? -/
namespace EPI.Incidence.Coble.TwoWeights.Disk
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open AlgebraicGeometry.Scheme.Modules
open ProjectiveMarks BlowCenter BlowBase Hartogs
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open BiranII Module IntegralSpecialization
open Bridge Seam Smoothing MarkedSlice PowerSeries
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
attribute [local instance] Hartogs.over
variable {K : Type u} [Field K] {b : Ten → PowerSeries K × PowerSeries K}
variable (e : Function.Injective (centres b)) (D : Div)


theorem map_extends (j : Γ(strict b D,⊤) → Γ(strict (centres b) D,⊤))
    (h : ∀ s, (polynomial (separate e) D (j s)).val = MvPolynomial.map constantCoeff (polynomial (series_sep e) D s).val)
    (g : Γ(strict (centres b) D,⊤)) :
    plane e D g ∈ extending D b ↔ ∃ u, j u = g := by
  rw [extending_iff]
  constructor
  · rintro ⟨z,u,r⟩
    obtain ⟨s,t⟩ := polynomial_onto (series_sep e) D
      ⟨Seam.unpack z,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (unpack_le z)⟩ u
    have l : plane e D (j s) = MvPolynomial.map constantCoeff (polynomial (series_sep e) D s).val := h s
    rw [t] at l
    exact ⟨s,plane_injective e D (l.trans r)⟩
  · rintro ⟨u,rfl⟩
    refine ⟨columnOf (series_sep e) D u,?_,?_⟩
    · rw [unpack_columnOf]
      exact polynomial_tests _ _ _
    · rw [unpack_columnOf]
      exact (h u).symm

section
variable {R : Type u} [CommRing R] {x : Ten → R × R} {v : Ten → K × K}

def ByRestriction (σ : R →+* K) (D : Div)
    (j : Γ(strict x D,⊤) → Γ(strict v D,⊤)) : Prop :=
  ∃ A : TangentBase.Reduction x σ v, IsClosedImmersion A.i ∧
    ∃ k : strict v D ≅ (pullback A.i).obj (strict x D),
      ∀ s, j s = k.inv.app ⊤ (pullTop A.i (strict x D) s)

theorem restrict_map (σ : R →+* K) (sur : Function.Surjective σ)
    (d : Separated (coordinates x)) (i : Function.Injective v)
    (a : PlaneBase.change σ (coordinates x) = coordinates v) :
    ∃ j : Γ(strict x D,⊤) → Γ(strict v D,⊤), ByRestriction σ D j ∧
      ∀ s, (polynomial (separate i) D (j s)).val = MvPolynomial.map σ (polynomial d D s).val := by
  obtain ⟨A⟩ := TangentBase.reduce_to d a
  obtain ⟨k,h⟩ := change_read σ d (separate i) A.i A.plane a D
  exact ⟨fun s => k.inv.app ⊤ (pullTop A.i (strict x D) s),⟨A,A.closed sur,k,fun s => rfl⟩,h⟩

end

theorem extends_iff :
    ∃ j : Γ(strict b D,⊤) → Γ(strict (centres b) D,⊤), ByRestriction constantCoeff D j ∧
      ∀ g, plane e D g ∈ extending D b ↔ ∃ u, j u = g := by
  obtain ⟨j,r,h⟩ := restrict_map D constantCoeff (fun x => ⟨C x,constantCoeff_C _⟩)
    (series_sep e) e (mark_change constantCoeff b)
  exact ⟨j,r,map_extends e D j h⟩

end
end EPI.Incidence.Coble.TwoWeights.Disk
