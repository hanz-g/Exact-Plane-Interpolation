import EPI.CornerCertificates

/-! Arbitrary defects on the plane. Every term in the numerical formula
is evaluated at its *generic* value, simultaneously for all subsets. -/
namespace EPI.Blocks
open BiranII EPIShared.ActualAtSitesMatrix Module LinearMap
noncomputable section
set_option autoImplicit false

section Inner
variable {K α : Type*} [Field K] [Fintype α] (m : α → ℕ) (j : ℕ)

def excess : ℕ := jetLength m - genericRank m (j+1)

theorem generic_inner (K : Type*) [Field K] [CharZero K] :
    ∃ p : α → K × K, Function.Injective p ∧ planeDim m p j = genericDim m j ∧
      bubbleExcess m p j = excess m j := by
  obtain ⟨_,⟨p,hp⟩,he⟩ := minimum_open (K := K) (fun _ : Bool => m)
    (fun t => if t then j+1 else j)
  have h : planeDim m p (j+1) = genericDim m (j+1) := (he p hp).2 true
  exact ⟨p,(he p hp).1,(he p hp).2 false,by
    rw [bubbleExcess,previous_sites,rank_at_min _ _ h,excess]⟩

theorem excess_eq (p : α → K × K) (h : planeDim m p (j+1) = genericDim m (j+1)) :
    bubbleExcess m p j = excess m j := by
  rw [bubbleExcess,previous_sites,rank_at_min _ _ h,excess]
end Inner

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq τ]
  {J : ι → Type*} [∀ i, Fintype (J i)]
  (b : ι → τ) (k : ι → ℕ) (n : ∀ i, J i → ℕ) (d : ℕ)

def genericCost (i : ι) : ℤ :=
  ((jetLength (n i) : ℤ) - tri (k i)) + genericDim (n i) (k i) - excess (n i) (k i)

def formula : Finset ι → ℤ := defects (faceDim k d)
  (fun i => (jetLength (n i) : ℤ) - tri (k i))
  (fun i => genericDim (n i) (k i)) (fun i => excess (n i) (k i))

section Chart
variable {A K : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
  (ev : K × K → A →ₐ[K] K) (C : Lower K d →ₗ[K] A) (T : Frame K A)
  (u : ι → K × K) (p : ∀ i, J i → K × K)

omit [CharZero K] in
theorem formula_eq (hu : outerFace ev C u k = faceDim k d)
    (hβ : ∀ i, planeDim (n i) (p i) (k i) = genericDim (n i) (k i))
    (hγ : ∀ i, bubbleExcess (n i) (p i) (k i) = excess (n i) (k i)) :
    defectValue ev C u k n p = formula k n d := by
  simp only [defectValue,formula,hu,hβ,hγ]

theorem from_chart [IsDomain A] (sep : ∀ a, (∀ z, ev z a = 0) → a = 0)
    (ht : ∀ z, cotangentSpan T (ev z))
    (hu : outerFace ev C u k = faceDim k d)
    (hf : ∀ y, fatAtMany ev C (allOrders n) y = ker (atSites (allOrders n) y d))
    (hp : ∀ i, Function.Injective (p i))
    (hβ : ∀ i, planeDim (n i) (p i) (k i) = genericDim (n i) (k i))
    (hγ : ∀ i, bubbleExcess (n i) (p i) (k i) = excess (n i) (k i))
    (hk : ∀ i j, b i = b j → k i = k j)
    (hc : ∀ i j, b i = b j → genericCost k n i = genericCost k n j) :
    ∃ B : ℤ, maximumAt (formula k n d) B ∧
      maximumAt (fun s => formula k n d (lift b s)) B ∧
      generalFrames (fun g => centreCount ev C T u k n p g = B) ∧
      (genericDim (allOrders n) d : ℤ) ≤ B := by
  have hc' (i j) (hij : b i = b j) : cost k n p i = cost k n p j := by
    simp only [cost,hβ,hγ]
    exact hc i j hij
  have hh : ∀ I J, blockCount b I = blockCount b J →
      outerFace ev C u k I = outerFace ev C u k J := by
    rw [hu]
    exact face_symmetry b k hk d
  obtain ⟨B,mx,hg,_,⟨y,hy⟩,he⟩ := defect_chart_blocks ev C T u k n p b sep ht hp
    hc' hh (tri d) (Int.ofNat_le.mpr (lower_dimension K d).symm.le)
  have hb := (he y hy).2.2
  rw [hf] at hb
  have all := (frames_iff ev C T u k n p b ht hc' hh B).mpr mx
  rw [formula_eq k n d ev C u p hu hβ hγ] at mx all
  exact ⟨B,all,mx,hg,(Int.ofNat_le.mpr (genericDim_le _ y d)).trans hb⟩

def Realizes : Prop :=
    ∃ (u : ι → K × K) (p : ∀ i, J i → K × K),
      Function.Injective u ∧ (∀ i, Function.Injective (p i)) ∧
      outerFace ev C u k = faceDim k d ∧
      (∀ i, planeDim (n i) (p i) (k i) = genericDim (n i) (k i)) ∧
      (∀ i, bubbleExcess (n i) (p i) (k i) = excess (n i) (k i)) ∧
      ∃ B : ℤ, maximumAt (formula k n d) B ∧
        maximumAt (fun s => formula k n d (lift b s)) B ∧
        generalFrames (fun g => centreCount ev C
          T u k n p g = B) ∧
        (genericDim (allOrders n) d : ℤ) ≤ B

theorem choose_defects [IsDomain A] (sep : ∀ a, (∀ z, ev z a = 0) → a = 0)
    (ht : ∀ z, cotangentSpan T (ev z))
    (hu : ∃ u, Function.Injective u ∧ outerFace ev C u k = faceDim k d)
    (hf : ∀ y, fatAtMany ev C (allOrders n) y = ker (atSites (allOrders n) y d))
    (hk : ∀ i j, b i = b j → k i = k j)
    (hc : ∀ i j, b i = b j → genericCost k n i = genericCost k n j) :
    Realizes b k n d ev C T := by
  obtain ⟨u,hi,h⟩ := hu
  choose p hp hβ hγ using fun i => generic_inner (n i) (k i) K
  exact ⟨u,p,hi,hp,h,hβ,hγ,from_chart b k n d ev C T u p sep ht h hf hp hβ hγ hk hc⟩

omit [CharZero K] in
theorem Realizes.bounds (h : Realizes b k n d ev C T) :
    ∃ B : ℤ, maximumAt (formula k n d) B ∧
      maximumAt (fun s => formula k n d (lift b s)) B ∧
      (genericDim (allOrders n) d : ℤ) ≤ B := by
  obtain ⟨_,_,_,_,_,_,_,B,all,mx,_,bound⟩ := h
  exact ⟨B,all,mx,bound⟩

end Chart

theorem plane_defects (K : Type*) [Field K] [CharZero K] [Infinite K]
    (hk : ∀ i j, b i = b j → k i = k j)
    (hc : ∀ i j, b i = b j → genericCost k n i = genericCost k n j) :
    Realizes b k n d affineEvaluation (Plane.sections K d) (Plane.frame K) := by
  let := domain_plane (K := K)
  have h := choose_defects (A := planeRing K) (K := K) b k n d affineEvaluation (Plane.sections K d) (Plane.frame K)
    (Plane.separate K) (Plane.span K) (plane_faces k d K) (fun y => Plane.fat_eq (allOrders n) y d) hk hc
  exact h

theorem numerical_bound
    (hk : ∀ i j, b i = b j → k i = k j)
    (hc : ∀ i j, b i = b j → genericCost k n i = genericCost k n j) :
    ∃ B : ℤ, maximumAt (formula k n d) B ∧
      maximumAt (fun s => formula k n d (lift b s)) B ∧
      max ((tri d : ℤ) - ∑ i, (jetLength (n i) : ℤ)) 0 ≤
        (genericDim (allOrders n) d : ℤ) ∧ (genericDim (allOrders n) d : ℤ) ≤ B := by
  obtain ⟨B,all,mx,bound⟩ := (plane_defects b k n d ℚ hk hc).bounds
  refine ⟨B,all,mx,?_,bound⟩
  rw [← Nat.cast_sum,← length_sigma]
  have h := expected_le d (allOrders n)
  omega

end
end EPI.Blocks
