import EPIThinProjTwistLocalFrame
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! Unique actual chart coordinates of a twisting-module section,
using the canonical homogeneous localization and the checked frame. -/
namespace BiranII.NativeProjWeightedChartReadback
open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ → σ) [GradedRing G]

def nativeTwistChartCoeff {f : A} (hf : f ∈ G 1) (n : ℤ)
    (s : Γ(Proj.twistingSheaf G n, Proj.basicOpen G f)) : Away G f :=
  (Proj.basicOpenIsoAway G f hf Nat.one_pos).inv
    ((Proj.twistingSheaf.epiThinChartSectionsLinearEquiv n f hf (Proj.basicOpen G f) le_rfl).symm s)

theorem nativeProjAwayToSection_injective {f : A} {d : ℕ} (hf : f ∈ G d) (hd : 0 < d) :
    Function.Injective (fun x : Away G f => Proj.awayToSection G f x) := by
  let e := Proj.basicOpenIsoAway G f hf hd
  have h (x : Away G f) : e.inv (Proj.awayToSection G f x) = x := by
    have h₀ := ConcreteCategory.congr_hom e.hom_inv_id x
    change e.inv (e.hom x) = x at h₀
    simpa only [e, Proj.basicOpenIsoAway_hom] using h₀
  exact Function.LeftInverse.injective h

theorem native_twist_chart_coeff_frame {f : A} (hf : f ∈ G 1) (n : ℤ)
    (s : Γ(Proj.twistingSheaf G n, Proj.basicOpen G f)) :
    (Proj.awayToSection G f (nativeTwistChartCoeff G hf n s)) •
      Proj.twistingSheaf.epiThinChartGenerator n f hf (Proj.basicOpen G f) le_rfl = s := by
  let e := Proj.basicOpenIsoAway G f hf Nat.one_pos
  let F := Proj.twistingSheaf.epiThinChartSectionsLinearEquiv n f hf (Proj.basicOpen G f) le_rfl
  let c := F.symm s
  have h₀ : e.hom (e.inv c) = c := ConcreteCategory.congr_hom e.inv_hom_id c
  have h₁ : Proj.awayToSection G f (nativeTwistChartCoeff G hf n s) = c := by
    simpa only [e, Proj.basicOpenIsoAway_hom, nativeTwistChartCoeff] using h₀
  rw [h₁]
  exact F.apply_symm_apply s

end
end BiranII.NativeProjWeightedChartReadback
