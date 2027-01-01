import EPI.QuartetChanges

/-! Actual polynomial lifts in all the marked ideals give the negative of the next coefficient in each collision row. -/
namespace EPI.Leading
open EPIOneMarkedRees EPI.PolynomialJet BiranII
open MvPolynomial Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {m n : ℕ} {f g : R K}

variable {ι : Type*} (w : ι → ℕ) (p : ι → K × K) {k : ℕ}

theorem any_layer {d : ℕ} (c : Lower K d) (i : Fin d) :
    layerCoeff K i.val (polynomial K d c) = c i :=
  funext (polynomial_coeff c i)

theorem previous_lift (c : Lower K (k+1+1)) (hc : atSites w p (k+1+1) c = 0) :
    layerAt w p (k+1) (c (Fin.last (k+1))) +
      layerAt w p k (c (Fin.last k).castSucc) ∈ previous (layerAt w p) k := by
  rw [previous_sites]
  refine ⟨-(fun i : Fin k => c i.castSucc.castSucc),?_⟩
  rw [split_sites,coprod_apply] at hc
  simp only [split_sites (k:=k),coprod_apply] at hc
  change (atSites w p k (fun i : Fin k => c i.castSucc.castSucc) +
    layerAt w p k (c (Fin.last k).castSucc)) + layerAt w p (k+1) (c (Fin.last (k+1))) = 0 at hc
  rw [add_assoc] at hc
  rw [map_neg]
  exact (eq_neg_of_add_eq_zero_right hc).symm.trans (add_comm _ _)

theorem polynomial_lift (x : Layer K (k+1)) (h : f ∈ system w p (k+1))
    (e : top (k+1) f = form K (k+1) x) :
    layerAt w p (k+1) x + layerAt w p k (layerCoeff K k f) ∈ previous (layerAt w p) k := by
  rw [← image_system] at h
  obtain ⟨c,hc,rfl⟩ := h
  have z := form_injective K (k+1) ((form_last c).trans e)
  rw [← z]
  have y := any_layer c (Fin.last k).castSucc
  exact y.symm ▸ previous_lift w p c (mem_ker.mp hc)

theorem negative_term (s : Collision.Split (layerAt w p)) (x : Layer K (k+1))
    (h : f ∈ system w p (k+1)) (e : top (k+1) f = form K (k+1) x) :
    s.row k (layerAt w p (k+1) x) =
      - (symbolKernel (layerAt w p) k).mkQ (layerCoeff K k f) :=
  s.lift_formula (polynomial_lift w p x h e)

theorem liftable (x : Layer K k) (u : x ∈ symbolKernel (layerAt w p) k) :
    ∃ f : R K, f ∈ system w p k ∧ top k f = form K k x := by
  have z := (kernel_form w p x).mp u
  rwa [symbol,filtered_step,Submodule.mem_map] at z

end
end EPI.Leading
