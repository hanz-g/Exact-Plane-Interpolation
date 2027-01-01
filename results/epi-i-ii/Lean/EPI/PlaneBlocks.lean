import EPI.BlockSymmetry
import EPI.PlaneChart

/-! In the affine plane every chart, frame, symmetry, and genericity input
in the critical block theorem is discharged. Only numerical corner
inequalities and the inner critical tests remain. -/
namespace EPI.Blocks
open BiranII Module LinearMap EPIShared.ActualAtSitesMatrix
noncomputable section
set_option autoImplicit false
section General
variable {K A V U ι τ : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Fintype ι] [DecidableEq ι] [DecidableEq τ] {J : ι → Type*} [∀ i, Fintype (J i)]
  (ev : U → A →ₐ[K] K) (C : V →ₗ[K] A) (T : Frame K A)
  (u : ι → U) (k : ι → ℕ) (n : ∀ i, J i → ℕ) (p : ∀ i, J i → K × K)
  (b : ι → τ)


theorem count_of_block_tests [IsDomain A] [Nonempty U]
    (sep : ∀ a, (∀ z, ev z a = 0) → a = 0)
    (ht : ∀ z, cotangentSpan T (ev z))
    (hk : ∀ i, critical (jetLength (n i)) (k i))
    (hinner : ∀ i, CriticalPrime (n i) (k i))
    (hc : ∀ i j, b i = b j →
      (jetLength (n i) : ℤ) - tri (k i) = (jetLength (n j) : ℤ) - tri (k j))
    (hh : ∀ I J, blockCount b I = blockCount b J → outerFace ev C u k I = outerFace ev C u k J)
    (χ : ℤ) (e : χ ≤ finrank K V)
    (ho : ∀ s : Finset τ, outerFace ev C u k (lift b s) ≤
      max (χ - ∑ i, (jetLength (n i) : ℤ)) 0 +
        ∑ i ∈ Finset.univ \ lift b s, ((jetLength (n i) : ℤ) - tri (k i))) :
    ∃ y : (Σ i, J i) → U, (finrank K (fatAtMany ev C (allOrders n) y) : ℤ) =
      max (χ - ∑ i, (jetLength (n i) : ℤ)) 0 := by
  obtain ⟨_,_,⟨y,hy⟩,he⟩ :=
    exact_of_block_tests ev C T u k n b sep ht hk hinner hc hh χ e ho
  exact ⟨y,(he y hy).2⟩

end General

variable {ι τ K : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq τ]
  [Field K] [CharZero K] {J : ι → Type*} [∀ i, Fintype (J i)]
  (b : ι → τ) (k : ι → ℕ) (n : ∀ i, J i → ℕ) (d : ℕ)

theorem plane_faces (K : Type*) [Field K] [CharZero K] :
    ∃ u : ι → K × K, Function.Injective u ∧
      outerFace affineEvaluation (Plane.sections K d) u k = faceDim k d := by
  let : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  obtain ⟨_,⟨u,hu⟩,he⟩ :=
    minimum_open (K := K) (fun I : Finset ι => raised k I) (fun _ => d)
  refine ⟨u,(he u hu).1,?_⟩
  funext I
  rw [outerFace,Plane.fat_eq]
  exact congrArg (Nat.cast : ℕ → ℤ) ((he u hu).2 I)

def TestCorners : Prop :=
  ∀ s : Finset τ, faceDim k d (lift b s) ≤
    max ((tri d : ℤ) - ∑ i, (jetLength (n i) : ℤ)) 0 +
      ∑ i ∈ Finset.univ \ lift b s, ((jetLength (n i) : ℤ) - tri (k i))

theorem plane_exact_of_count {ι : Type*} [Fintype ι]
    {m : ι → ℕ} (p : ι → K × K)
    (h : (finrank K (ker (atSites m p d)) : ℤ) =
      max ((tri d : ℤ) - jetLength m) 0) : genericExact K m d := by
  apply generic_of_one _ p
  unfold planeExact planeDim
  omega

theorem plane_blocks_of_chart {A : Type*} [CommRing A] [Algebra K A] [IsDomain A]
    (ev : K × K → A →ₐ[K] K) (C : Lower K d →ₗ[K] A) (T : Frame K A)
    (sep : ∀ a, (∀ z, ev z a = 0) → a = 0)
    (ht : ∀ z, cotangentSpan T (ev z))
    (u : ι → K × K) (hu : outerFace ev C u k = faceDim k d)
    (hf : ∀ y, fatAtMany ev C (allOrders n) y = ker (atSites (allOrders n) y d))
    (hk : ∀ i, critical (jetLength (n i)) (k i))
    (hinner : ∀ i, CriticalPrime (n i) (k i))
    (hl : ∀ i j, b i = b j → jetLength (n i) = jetLength (n j))
    (ho : TestCorners b k n d) :
    genericExact K (allOrders n) d := by
  have hk' (i j) (h : b i = b j) : k i = k j :=
    critical_unique (hk i) (by rw [hl i j h];exact hk j)
  have hc (i j) (h : b i = b j) :
      (jetLength (n i) : ℤ) - tri (k i) = (jetLength (n j) : ℤ) - tri (k j) := by
    rw [hl i j h,hk' i j h]
  have hh : ∀ I J, blockCount b I = blockCount b J →
      outerFace ev C u k I =
        outerFace ev C u k J := by
    rw [hu]
    exact face_symmetry b k hk' d
  obtain ⟨y,h⟩ :=
    count_of_block_tests ev C T
      u k n b sep ht hk hinner hc hh (tri d)
      (Int.ofNat_le.mpr (lower_dimension K d).symm.le) (by rw [hu];exact ho)
  rw [hf,← Nat.cast_sum,← length_sigma] at h
  exact plane_exact_of_count d y h


theorem plane_blocks (K : Type*) [Field K] [CharZero K]
    (hk : ∀ i, critical (jetLength (n i)) (k i))
    (hinner : ∀ i, CriticalPrime (n i) (k i))
    (hl : ∀ i j, b i = b j → jetLength (n i) = jetLength (n j))
    (ho : TestCorners b k n d) :
    genericExact K (allOrders n) d := by
  let : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  let := domain_plane (K := K)
  obtain ⟨u,_,hu⟩ := plane_faces k d K
  exact plane_blocks_of_chart b k n d affineEvaluation (Plane.sections K d) (Plane.frame K)
    (Plane.separate K) (Plane.span K) u hu (fun y => Plane.fat_eq (allOrders n) y d)
    hk hinner hl ho

end
end EPI.Blocks
