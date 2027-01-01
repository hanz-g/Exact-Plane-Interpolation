import BiranIISeparatePlane

/-! The representative of an arbitrary jet at the isolated point is the
    translate of its Taylor polynomial times a one-point CRT mask. -/
namespace BiranII
open Polynomial
noncomputable section
variable {K ι : Type*} [Field K] [Infinite K]

theorem jet_characterization {d n : ℕ} (p : K × K) (c : Lower K d) (b : Lower K n)
    (h : vanishes n p ((fun z => planeValue b (-p+z)) - planeValue c)) :
    truncatedJet p n d c = b := by
  symm
  funext i
  rw [← sub_eq_zero]
  apply (hom_zero_iff _).mpr
  intro w
  obtain ⟨F,hF,hx⟩ := h w
  have e : planeLine 0 w b - planeLine p w c = F := by
    apply Polynomial.funext
    intro t
    rw [eval_sub,planeLine_eval,planeLine_eval,hF,Pi.sub_apply,neg_add_cancel_left,zero_add]
  have g := X_pow_dvd_iff.mp hx _ i.isLt
  rw [← e,coeff_sub,origin_coeff,layer_in,planeLine_coeff p w c n i] at g
  change valueMap K i.val w _ = 0
  rw [map_sub]
  exact g

theorem jet_single [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (p : ι → K × K)
    (hp : Function.Injective p) (i : ι) (b : Lower K (n i)) :
    ∃ d, ∃ c : Lower K d, atSites n p d c = Pi.single i b := by
  obtain ⟨g,hg,hgi,hg'⟩ := finite_mask n p hp i (Finset.univ.erase i) (Finset.notMem_erase _ _)
  let u : K × K → K := fun z => planeValue b (-(p i)+z)
  have hu : finitePlane u := ⟨_,truncatedJet (-(p i)) _ _ b,funext (fun z => translated_value _ z b)⟩
  obtain ⟨d,c,hc⟩ := finite_plane_mul hg hu
  refine ⟨d,c,?_⟩
  funext j
  change truncatedJet (p j) (n j) d c = _
  by_cases e : j = i
  · subst j
    rw [Pi.single_eq_same]
    apply jet_characterization
    rw [hc]
    change vanishes _ _ (u-g*u)
    rw [show u-g*u = (1-g)*u by ring]
    exact vanishes_left hgi hu
  · rw [Pi.single_eq_of_ne e,jet_zero_iff,hc]
    exact vanishes_left (hg' j (Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩)) hu
end
end BiranII
