import EPIPaperICobleWeightedAssociatedGradedIndependence

/-! Every local weight-ℓ class, modulo the actual next ideal, admits
the stated (1,2)-weight homogeneous representative. This existence part
needs no regularity; its uniqueness modulo (U,V) is the sibling result. -/
namespace EPIPaperI.CobleWeightedAssociatedGradedSpanning
open EPIPaperI.CobleWeightedCartierLift
open EPIPaperI.CobleWeightedRegularPairDivision
open EPIPaperI.CobleWeightedAssociatedGradedIndependence
set_option autoImplicit false
noncomputable section
universe u
variable {R : Type u} [CommRing R]

theorem weighted_classes_have_homogeneous_representatives (U V : R) (l : ℕ) :
    ∀ w : R, w ∈ weightIdeal U V l → ∃ c : ℕ → R,
      w - homogeneousWeightLift U V l c ∈ weightIdeal U V (l+1) := by
  have hV : V ∈ weightIdeal U V 2 := by
    simpa only [pow_zero,pow_one,one_mul] using (weight_monomial U V 2 0 1 (by decide))
  induction l using Nat.twoStepInduction with
  | zero =>
    intro w _
    exact ⟨fun _ => w, by simp [homogeneousWeightLift]⟩
  | one =>
    intro w hw
    rw [weight_split_V] at hw
    obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp hw
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hx
    obtain ⟨z,_,hz⟩ := Ideal.mem_span_singleton_mul.mp hy
    refine ⟨fun _ => a, ?_⟩
    change w-a*U ∈ weightIdeal U V 2
    rw [←hxy,ha,←hz,pow_one,show U*a+V*z-a*U = z*V by ring]
    exact (weightIdeal U V 2).mul_mem_left z hV
  | more l ih _ =>
    intro w hw
    have hsplit : weightIdeal U V (l+2) =
        Ideal.span ({U^(l+2)} : Set R) ⊔ Ideal.span ({V} : Set R) * weightIdeal U V l := by
      simpa only [Nat.add_sub_cancel] using (weight_split_V U V (l+2))
    rw [hsplit] at hw
    obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp hw
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hx
    obtain ⟨z,hz,he⟩ := Ideal.mem_span_singleton_mul.mp hy
    obtain ⟨c,hc⟩ := ih z hz
    let c' : ℕ → R := fun j => match j with | 0 => a | j+1 => c j
    refine ⟨c', ?_⟩
    change w - (a*U^(l+2)+V*homogeneousWeightLift U V l c) ∈ weightIdeal U V ((l+2)+1)
    have h : w - (a*U^(l+2)+V*homogeneousWeightLift U V l c) =
        V*(z-homogeneousWeightLift U V l c) := by rw [←hxy,ha,←he]; ring
    rw [h]
    have hi : 2+(l+1) = (l+2)+1 := by omega
    simpa only [hi] using mul_mem_weight hV hc

end
end EPIPaperI.CobleWeightedAssociatedGradedSpanning
