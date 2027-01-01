import EPIPaperIMovingBlowupCoordinates

/-! The exceptional correction is a linear function of precisely
the low jet rows. It is defined over the residue field itself. -/
namespace EPI.Incidence.Coble.TwoWeights
noncomputable section
set_option autoImplicit false
open Smoothing hiding ray
open Bridge Seam PlaneBlowup EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
open EPIShared.ActualAtSitesMatrix Finset
variable {A B : Type*} [CommRing A] [CommRing B] {d : A} {m : ℕ}

def jetCorrection (i : Fin 2) (m : ℕ) (a : Column m → A) : Bin A :=
  ∑ u, C (a u) * (X 0 ^ (slot u).degree - X 0 ^ m) * X 1 ^ (slot u) i.rev

theorem correction_calc (i : Fin 2) (m : ℕ) (g : Bin A) :
    polarMap i g - X 0 ^ m * cut i m g = jetCorrection i m (pack m g) := by
  classical
  let U := univ.image (slot (n := m))
  let S := g.support ∪ U
  let h (e : Fin 2 →₀ ℕ) : Bin A :=
    C (g.coeff e) * X 0 ^ e.degree * X 1 ^ e i.rev -
    X 0 ^ m * (C (g.coeff e) * X 0 ^ (e.degree-m) * X 1 ^ e i.rev)
  calc
    _ = ∑ e ∈ g.support, h e := by
      conv_lhs => lhs; rw [g.as_sum,map_sum]
      simp only [h,cut,Finset.mul_sum,← Finset.sum_sub_distrib,polar_term]
    _ = ∑ e ∈ S, h e := by
      apply Finset.sum_subset (subset_union_left)
      intro e _ t
      simp only [h,notMem_support_iff.mp t,map_zero,zero_mul,mul_zero,sub_zero]
    _ = ∑ e ∈ U, h e := by
      symm
      apply Finset.sum_subset (subset_union_right)
      intro e _ t
      have d : m ≤ e.degree := by
        by_contra! z
        obtain ⟨u,rfl⟩ := slot_exists z
        exact t (mem_image.mpr ⟨u,mem_univ _,rfl⟩)
      dsimp [h]
      rw [show (X 0 : Bin A) ^ e.degree = X 0 ^ m * X 0 ^ (e.degree-m) by
        rw [← pow_add,Nat.add_sub_of_le d]]
      ring
    _ = _ := by
      rw [show U = univ.image (slot (n := m)) from rfl,
        sum_image (slot_inj m).injOn,jetCorrection]
      apply Finset.sum_congr rfl
      intro u _
      have b : (slot u).degree ≤ m := (slot_degree u).le.trans u.1.isLt.le
      simp only [pack,h,Nat.sub_eq_zero_of_le b,pow_zero]
      ring

theorem correction_map (σ : A →+* B) (i : Fin 2) (a : Column m → A) :
    MvPolynomial.map σ (jetCorrection i m a) = jetCorrection i m (σ ∘ a) := by
  simp only [jetCorrection,map_sum,map_mul,map_sub,map_C,map_pow,map_X,Function.comp_apply]

theorem correction_scale (i : Fin 2) (a : Column m → A) (d : A) :
    jetCorrection i m (fun j => d * a j) = C d * jetCorrection i m a := by
  simp only [jetCorrection,Finset.mul_sum,map_mul,mul_assoc]

end
end EPI.Incidence.Coble.TwoWeights
