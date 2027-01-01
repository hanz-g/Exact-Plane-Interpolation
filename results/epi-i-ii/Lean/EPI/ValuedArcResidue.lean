import EPI.ValuedArcEquation

/-! Residues of every integral representative are algebraic over the base. In particular an extension of the parameter valuation has the original residue field when the base is algebraically closed. -/
namespace EPI.Incidence.Coble.ValuedArc
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {ι₀ : PowerSeries K →+* A} {g : A →+* Geometric K} {q : A →+* L}
variable {e : K →+* L}

open Polynomial

theorem descends (i : Function.Injective g) (u : g.comp ι₀ = genericMap K)
    (s : q.comp ι₀ = e.comp PowerSeries.constantCoeff) (x : A) :
    ∃ p : Polynomial K, p ≠ 0 ∧ eval₂ e (q x) p = 0 := by
  obtain ⟨p,⟨n,h⟩,l⟩ := relation (g x)
  have a : eval₂ ι₀ x p = 0 := by
    apply i
    rw [hom_eval₂,u,l,map_zero]
  refine ⟨p.map PowerSeries.constantCoeff,?_,?_⟩
  · intro t
    have k := congrArg (fun f : Polynomial K => f.coeff n) t
    simp [coeff_map,h] at k
  rw [eval₂_map,← s,← hom_eval₂,a,map_zero]

theorem residue_bijective [IsAlgClosed K] (i : Function.Injective g)
    (u : g.comp ι₀ = genericMap K) (s : q.comp ι₀ = e.comp PowerSeries.constantCoeff)
    (b : Function.Surjective q) : Function.Bijective e := by
  apply IsAlgClosed.ringHom_bijective_of_isIntegral
  let := e.toAlgebra
  intro x
  obtain ⟨z,rfl⟩ := b x
  have h : IsAlgebraic K (q z) := descends i u s z
  exact h.isIntegral

theorem residue_constant [IsLocalRing A] (h : IsLocalHom ι₀) :
    (IsLocalRing.residue A).comp ι₀ =
    (((IsLocalRing.residue A).comp ι₀).comp PowerSeries.C).comp PowerSeries.constantCoeff := by
  ext f
  change IsLocalRing.residue A (ι₀ f) =
    IsLocalRing.residue A (ι₀ (PowerSeries.C (PowerSeries.constantCoeff f)))
  rw [← sub_eq_zero,← map_sub,← map_sub]
  by_contra n
  have w := h.map_nonunit _ ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp n)
  rw [PowerSeries.isUnit_iff_constantCoeff,map_sub,PowerSeries.constantCoeff_C,sub_self] at w
  exact w.ne_zero rfl

end
end EPI.Incidence.Coble.ValuedArc
