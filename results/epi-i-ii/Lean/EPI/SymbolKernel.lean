import EPI.LeadingLayer
import BiranIINormalizedRows

/-! Identification with the original symbolKernel, before replacing it by a numerical codimension. -/
namespace EPI.Leading
open EPIOneMarkedRees EPI.PolynomialJet BiranII
open MvPolynomial Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {m n : ℕ} {f g : R K}

variable {ι : Type*} (w : ι → ℕ) (p : ι → K × K) {k : ℕ}

theorem kernel_iff (x : Layer K k) :
    x ∈ symbolKernel (layerAt w p) k ↔
      ∃ c : Lower K (k+1), c ∈ ker (atSites w p (k+1)) ∧ c (Fin.last k) = x := by
  rw [symbolKernel,previous_sites,mem_ker,comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨Fin.snoc (α := fun i : Fin (k+1) => Layer K i.val) (-y) x,?_,Fin.snoc_last ..⟩
    rw [mem_ker,split_sites,coprod_apply]
    simp only [Fin.snoc_castSucc,Fin.snoc_last,map_neg,hy,neg_add_cancel]
  · rintro ⟨c,hc,rfl⟩
    rw [mem_ker,split_sites,coprod_apply] at hc
    refine ⟨-(fun i : Fin k => c i.castSucc),?_⟩
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_right hc).symm

theorem kernel_form (x : Layer K k) :
    x ∈ symbolKernel (layerAt w p) k ↔ form K k x ∈ symbol w p k := by
  rw [kernel_iff,symbol,filtered]
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact ⟨_,⟨c,hc,rfl⟩,(form_last c).symm⟩
  · rintro ⟨_,⟨c,hc,rfl⟩,e⟩
    exact ⟨c,hc,form_injective K k ((form_last c).trans e)⟩

theorem kernel_image (k : ℕ) :
    (symbolKernel (layerAt w p) k).map (form K k) = symbol w p k := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact (kernel_form w p x).mp hx
  · intro f hf
    have e := form_of_coeff (symbol_le w p k hf)
    exact ⟨_,(kernel_form w p _).mpr (e.symm ▸ hf),e⟩

theorem kernel_rank (k : ℕ) :
    finrank K (symbolKernel (layerAt w p) k) = finrank K (symbol w p k) := by
  rw [← kernel_image]
  exact (Submodule.equivMapOfInjective _ (form_injective K k) _).finrank_eq

theorem codimension (k : ℕ) :
    innerSize (layerAt w p) k + finrank K (symbol w p k) = k+1 := by
  rw [innerSize,codim,← kernel_rank]
  have u := Submodule.finrank_le (symbolKernel (layerAt w p) k)
  rw [Nat.sub_add_cancel u]
  simp [Layer]


end
end EPI.Leading
