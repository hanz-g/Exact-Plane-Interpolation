import EPIPaperIWeightedIndependence
import Mathlib.LinearAlgebra.Isomorphisms

/-! A coordinate description of I_w/I_{w+1}, encoded as the
image of I_w inside A/I_{w+1}. The result remembers how every
representative reads in these coordinates. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
variable {A B : Type*} [CommRing A] [CommRing B]
variable {x y t g : A} {p q w u m r : ℕ} {ρ : A →+* B}

open LinearMap

abbrev gradedPiece (x t : A) (q w : ℕ) :=
  (initialWeightIdeal x t q w).map (initialWeightIdeal x t q (w+1)).mkQ

abbrev baseCurve (x t : A) := Ideal.span ({x,t} : Set A)

def residuesAt (x t : A) (n : ℕ) :
    (Fin n → A) →ₗ[A] (Fin n → A ⧸ baseCurve x t) :=
  LinearMap.pi fun i => (baseCurve x t).mkQ.comp (LinearMap.proj i)

theorem residues_onto (x t : A) (n : ℕ) : Function.Surjective (residuesAt x t n) := by
  intro u
  choose a h using fun i => (baseCurve x t).mkQ_surjective (u i)
  exact ⟨a,funext h⟩

def weightedSum (x t : A) (q w : ℕ) : (Fin (w/q+1) → A) →ₗ[A] A where
  toFun a := ∑ i, a i * (x^i.val*t^(w-q*i.val))
  map_add' a b := by simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' r a := by simp only [Pi.smul_apply,smul_eq_mul, RingHom.id_apply,
    Finset.mul_sum,mul_assoc]

theorem weighted_mem (x t : A) (q w : ℕ) (a : Fin (w/q+1) → A) :
    weightedSum x t q w a ∈ initialWeightIdeal x t q w := by
  change (∑ i, a i * (x^i.val*t^(w-q*i.val))) ∈ _
  apply Submodule.sum_mem
  intro i _
  exact Ideal.mul_mem_left _ _ (monomial_mem_initialWeightIdeal x t q w i.val (w-q*i.val) (by omega))

def grClass (x t : A) (q w : ℕ) :
    (Fin (w/q+1) → A) →ₗ[A] gradedPiece x t q w :=
  ((initialWeightIdeal x t q (w+1)).mkQ.comp (weightedSum x t q w)).codRestrict _
    (fun a => ⟨_,weighted_mem x t q w a,rfl⟩)

theorem grClass_onto (x t : A) (w : ℕ) (hq : 0 < q) :
    Function.Surjective (grClass x t q w) := by
  rintro ⟨_,g,hg,rfl⟩
  obtain ⟨a,h⟩ := layer_representation x t g q w hq hg
  exact ⟨a,Subtype.ext ((Submodule.Quotient.eq _).mpr h).symm⟩

theorem grClass_kernel [IsDomain A] [IsDomain B] (P : Parameter ρ t)
    (hx : ρ x ≠ 0) (w : ℕ) (hq : 0 < q) :
    ker (grClass x t q w) = ker (residuesAt x t (w/q+1)) := by
  ext a
  rw [mem_ker,mem_ker]
  constructor
  · intro e
    have h : weightedSum x t q w a ∈ initialWeightIdeal x t q (w+1) :=
      (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val e)
    exact funext fun i => (Submodule.Quotient.mk_eq_zero _).mpr
      (P.all_coefficients hx hq a h i)
  · intro e
    have f := layer_coefficients_descend x t q w hq a 0
      (fun i => congrFun (e.trans (map_zero (residuesAt x t (w/q+1))).symm) i)
    simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,sub_zero] at f
    exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).mpr f)

variable [IsDomain A] [IsDomain B]

def Parameter.coordinates (P : Parameter ρ t) (hx : ρ x ≠ 0) (w : ℕ) (hq : 0 < q) :
    gradedPiece x t q w ≃ₗ[A] (Fin (w/q+1) → A ⧸ baseCurve x t) := by
  have h := grClass_kernel P hx w hq
  let E := grClass x t q w
  let R := residuesAt x t (w/q+1)
  let f := E.liftOfSurjective (grClass_onto x t w hq) ⟨R,h.le⟩
  let g := R.liftOfSurjective (residues_onto _ _ _) ⟨E,h.ge⟩
  refine LinearEquiv.ofLinearMap f g ?_ ?_
  · apply LinearMap.ext
    intro v
    obtain ⟨a,rfl⟩ := residues_onto _ _ _ v
    change f (g (R a)) = R a
    simp only [f,g,equivOfSurjective_apply]
  · apply LinearMap.ext
    intro u
    obtain ⟨a,rfl⟩ := grClass_onto x t w hq u
    change g (f (E a)) = E a
    simp only [f,g,equivOfSurjective_apply]

theorem Parameter.coordinates_read (P : Parameter ρ t) (hx : ρ x ≠ 0) (w : ℕ) (hq : 0 < q)
    (a : Fin (w/q+1) → A) :
    P.coordinates hx w hq (grClass x t q w a) = residuesAt x t (w/q+1) a :=
  LinearMap.equivOfSurjective_apply _ (grClass_kernel P hx w hq).le

end
end EPI.Incidence.Coble.TwoWeights
