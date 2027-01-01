import BiranIISites
import BiranIIFinite

/-! Splitting the actual inner jet sum into low Taylor terms and its
    regular tail, for any relative size of the two degree bounds. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K : Type*} [Field K] {ι : Type*} {d k : ℕ}

def layerOf (K : Type*) [Field K] (d m : ℕ) : Lower K d →ₗ[K] Layer K m :=
  if h : m < d then proj (⟨m,h⟩ : Fin d) else 0

def lowPart (K : Type*) [Field K] (d k : ℕ) : Lower K d →ₗ[K] Lower K k :=
  LinearMap.pi (fun i => layerOf K d i.val)

theorem layer_in (c : Lower K d) (i : Fin d) : layerOf K d i.val c = c i := by
  unfold layerOf
  rw [dite_eq_left i.isLt]
  rfl

theorem layer_out (c : Lower K d) {m : ℕ} (h : d ≤ m) : layerOf K d m c = 0 := by
  unfold layerOf
  rw [dite_eq_right (Nat.not_lt.mpr h)]
  rfl

theorem low_self (c : Lower K d) : lowPart K d d c = c :=
  funext (layer_in c)

def layerImage (d : ℕ) (n : ι → ℕ) (p : ι → K × K) (a b t : K) (ht : t ≠ 0) (m : ℕ) :
    Lower K d →ₗ[K] Targets K n :=
  (layerAt n p m).comp (((binaryMotion (m+1) a b t ht).symm.toLinearMap).comp (layerOf K d m))

theorem site_series (c : Lower K d) (n : ι → ℕ) (p : ι → K × K)
    (a b t : K) (ht : t ≠ 0) (u : K) (k : ℕ) :
    atSites n p k (moveLower k a b t ht (down k u (lowPart K d k c))) =
      ∑ m ∈ Finset.range k, u^m • layerImage d n p a b t ht m c := by
  rw [site_sum,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  change layerAt n p i.val ((binaryMotion (i.val+1) a b t ht).symm
    (u^i.val • layerOf K d i.val c)) = _
  rw [map_smul,map_smul]
  rfl

def tailSeries (d k : ℕ) (n : ι → ℕ) (p : ι → K × K)
    (a b t : K) (ht : t ≠ 0) (u : K) : Lower K d →ₗ[K] Targets K n :=
  ∑ i : Fin (d+1), u^i.val • layerImage d n p a b t ht (k+i.val)

theorem tail_path (c : Lower K d) (k : ℕ) (n : ι → ℕ) (p : ι → K × K)
    (a b t : K) (ht : t ≠ 0) :
    polyPath (fun u => tailSeries d k n p a b t ht u c) := by
  simp only [tailSeries,LinearMap.sum_apply]
  exact path_sum (f := fun (i : Fin (d+1)) u => u^i.val • layerImage d n p a b t ht (k+i.val) c)
    (fun i => path_scale (path_const _) _)

theorem tail_zero (c : Lower K d) (k : ℕ) (n : ι → ℕ) (p : ι → K × K)
    (a b t : K) (ht : t ≠ 0) :
    tailSeries d k n p a b t ht 0 c =
      layerAt n p k ((binaryMotion (k+1) a b t ht).symm (layerOf K d k c)) := by
  rw [tailSeries,Finset.sum_eq_single (0 : Fin (d+1))]
  · simp only [Fin.val_zero,Nat.add_zero,pow_zero,one_smul]
    rfl
  · intro i _ hi
    rw [zero_pow (by exact fun h => hi (Fin.ext h) : i.val ≠ 0),zero_smul]
  · simp

theorem full_series (c : Lower K d) (k : ℕ) (n : ι → ℕ) (p : ι → K × K)
    (a b t : K) (ht : t ≠ 0) (u : K) :
    atSites n p d (moveLower d a b t ht (down d u c)) =
      atSites n p k (moveLower k a b t ht (down k u (lowPart K d k c))) +
      u^k • tailSeries d k n p a b t ht u c := by
  have s := site_series c n p a b t ht u d
  rw [low_self] at s
  rw [s,site_series]
  let f (m : ℕ) := u^m • layerImage d n p a b t ht m c
  have e : ∑ i ∈ Finset.range d, f i = ∑ i ∈ Finset.range (k+(d+1)), f i := by
    apply Finset.sum_subset (Finset.range_mono (by omega : d ≤ k+(d+1)))
    intro i _ hi
    have h : d ≤ i := Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))
    simp only [f, layerImage,comp_apply, layer_out c h,map_zero,smul_zero]
  rw [Finset.sum_range_add] at e
  refine e.trans (congrArg ((∑ i ∈ Finset.range k, f i) + ·) ?_)
  rw [← Fin.sum_univ_eq_sum_range, tailSeries, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [f,pow_add, mul_smul]
  rfl

end
end BiranII
