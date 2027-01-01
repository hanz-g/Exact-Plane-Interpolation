import BiranIIJets
import BiranIIPoints

/-! Jets at a finite configuration, and an actual motion of all affine points. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K : Type*} [Field K] {ι : Type*} {k : ℕ}

abbrev Targets (K : Type*) (n : ι → ℕ) := ∀ i, Lower K (n i)

theorem target_dimension (K : Type*) [Field K] [Fintype ι] (n : ι → ℕ) :
    finrank K (Targets K n) = jetLength n := by
  unfold Targets jetLength
  rw [finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ => lower_dimension K (n i)

def layerAt (n : ι → ℕ) (p : ι → K × K) (k : ℕ) :
    Layer K k →ₗ[K] Targets K n := LinearMap.pi (fun i => layerJet (p i) (n i) k)

def atSites (n : ι → ℕ) (p : ι → K × K) (d : ℕ) :
    Lower K d →ₗ[K] Targets K n := LinearMap.pi (fun i => truncatedJet (p i) (n i) d)

theorem site_sum (n : ι → ℕ) (p : ι → K × K) (c : Lower K k) :
    atSites n p k c = ∑ i, layerAt n p i.val (c i) := by
  funext l
  change truncatedJet (p l) (n l) k c = _
  rw [truncatedJet,LinearMap.sum_apply,Finset.sum_apply]
  rfl

theorem site_zero_iff [Infinite K] (n : ι → ℕ) (p : ι → K × K) (c : Lower K k) :
    atSites n p k c = 0 ↔ ∀ i, vanishes (n i) (p i) (planeValue c) := by
  rw [funext_iff]
  exact forall_congr' fun i => jet_zero_iff (n i) (p i) c

def moveLower (k : ℕ) (a b t : K) (ht : t ≠ 0) : Lower K k ≃ₗ[K] Lower K k :=
  LinearEquiv.piCongrRight (fun i => (binaryMotion (i.val+1) a b t ht).symm)

def zoom (u : K) (G : (K × K) ≃ₗ[K] (K × K)) : (K × K) →ₗ[K] (K × K) := u • G.toLinearMap

theorem zoom_bijective {u : K} (hu : u ≠ 0) (G : (K × K) ≃ₗ[K] (K × K)) :
    Function.Bijective (zoom u G) := by
  constructor
  · intro p q h
    apply G.injective
    exact smul_right_injective _ hu h
  · intro p
    refine ⟨G.symm (u⁻¹ • p),?_⟩
    change u • G _ = _
    rw [G.apply_symm_apply,smul_inv_smul₀ hu]

theorem vanishes_change (m : ℕ) (p : K × K) (f : K × K → K)
    (M : (K × K) →ₗ[K] (K × K)) (hM : Function.Surjective M) :
    vanishes m p (f ∘ M) ↔ vanishes m (M p) f := by
  constructor
  · intro h w
    obtain ⟨v,rfl⟩ := hM w
    obtain ⟨l,hl,hd⟩ := h v
    exact ⟨l,fun s => by simpa only [Function.comp_apply,map_add,map_smul] using hl s,hd⟩
  · intro h v
    obtain ⟨l,hl,hd⟩ := h (M v)
    exact ⟨l,fun s => by simpa only [Function.comp_apply,map_add,map_smul] using hl s,hd⟩

theorem zoom_value (a b t : K) (ht : t ≠ 0) (u : K) (c : Lower K k) :
    planeValue (moveLower k a b t ht (down k u c)) =
      planeValue c ∘ zoom u (pointMotion a b t ht).symm := by
  funext p
  unfold planeValue
  change _ = ∑ i, homValue (c i) (u • ((pointMotion a b t ht).symm p))
  refine Finset.sum_congr rfl fun i _ => ?_
  change homValue ((binaryMotion (i.val+1) a b t ht).symm (u^i.val • c i)) p = _
  rw [represents_symm (point_motion i.val a b t ht), hom_smul]
  exact (valueMap K i.val _).map_smul (u^i.val) (c i)

theorem zoom_sites [Infinite K] (n : ι → ℕ) (p : ι → K × K) (a b t : K)
    (ht : t ≠ 0) {u : K} (hu : u ≠ 0) (c : Lower K k) :
    atSites n p k (moveLower k a b t ht (down k u c)) = 0 ↔
      atSites n (zoom u (pointMotion a b t ht).symm ∘ p) k c = 0 := by
  rw [site_zero_iff,site_zero_iff,zoom_value]
  exact forall_congr' fun i => vanishes_change _ _ _ _ (zoom_bijective hu _).2

end
end BiranII
