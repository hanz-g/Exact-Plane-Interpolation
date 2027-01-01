import EPI.LeadingForms

/-! Binary coefficients in the order used by the original Hasse layers. -/
namespace EPI.Leading
open EPIOneMarkedRees EPI.PolynomialJet BiranII
open MvPolynomial Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {m n : ℕ} {f g : R K}

variable {k : ℕ}

def layerCoeff (K : Type*) [Field K] (k : ℕ) : R K →ₗ[K] Layer K k where
  toFun f := fun i => f.coeff (index i.val i.rev.val)
  map_add' a b := by ext i;simp
  map_smul' s a := by ext i;simp

theorem layerCoeff_top (k : ℕ) (f : R K) :
    layerCoeff K k (top k f) = layerCoeff K k f := by
  funext i
  change (top k f).coeff _ = f.coeff _
  rw [top,coeff_homogeneousComponent,index_degree,rev_total,ite_eq_left rfl]

theorem layerCoeff_last (x : Lower K (k+1)) :
    layerCoeff K k (top k (polynomial K (k+1) x)) = x (Fin.last k) := by
  rw [layerCoeff_top]
  funext i
  exact polynomial_coeff x (Fin.last k) i

def coefficient (K : Type*) [Field K] (k : ℕ) : forms K k →ₗ[K] Layer K k :=
  (layerCoeff K k).domRestrict (forms K k)

theorem coefficient_onto (K : Type*) [Field K] (k : ℕ) :
    Function.Surjective (coefficient K k) := by
  intro x
  let c : Lower K (k+1) := Fin.snoc (α := fun i : Fin (k+1) => Layer K i.val) 0 x
  refine ⟨⟨_,homogeneousComponent_mem k (polynomial K (k+1) c)⟩,?_⟩
  exact (layerCoeff_last c).trans (Fin.snoc_last ..)

theorem coefficient_bijective (K : Type*) [Field K] (k : ℕ) :
    Function.Bijective (coefficient K k) := by
  let := forms_finite K k
  have e : finrank K (forms K k) = finrank K (Layer K k) := by rw [forms_rank];simp [Layer]
  have h := coefficient_onto K k
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mpr h,h⟩

def coordinates (K : Type*) [Field K] (k : ℕ) : forms K k ≃ₗ[K] Layer K k :=
  LinearEquiv.ofBijective (coefficient K k) (coefficient_bijective K k)

def form (K : Type*) [Field K] (k : ℕ) : Layer K k →ₗ[K] R K :=
  (forms K k).subtype.comp (coordinates K k).symm.toLinearMap

theorem form_injective (K : Type*) [Field K] (k : ℕ) : Function.Injective (form K k) :=
  (forms K k).subtype_injective.comp (coordinates K k).symm.injective

theorem form_coeff (k : ℕ) (x : Layer K k) : layerCoeff K k (form K k x) = x :=
  (coordinates K k).apply_symm_apply x

theorem form_of_coeff (hf : f ∈ forms K k) : form K k (layerCoeff K k f) = f :=
  congrArg Subtype.val ((coordinates K k).symm_apply_apply ⟨f,hf⟩)

theorem form_last (x : Lower K (k+1)) :
    form K k (x (Fin.last k)) = top k (polynomial K (k+1) x) := by
  rw [← layerCoeff_last x]
  exact form_of_coeff (homogeneousComponent_mem ..)

end
end EPI.Leading
