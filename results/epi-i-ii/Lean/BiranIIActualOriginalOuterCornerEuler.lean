import BiranIIActualOriginalOrdinarySurfaceOffFiniteMarks
import BiranIINativeOfficialOrdinaryMarkedWeightedEuler
import BiranIIOriginalProjectiveBaseLineFinite
import EPIThickeningCentralDivisor
import BiranIIDefects

/-! The full original Euler characteristic of every raised-subset
outer line in Corollary 3.2. This holds on the actual same official
blowup, without H² vanishing, and retains the literal signed adjustment
for every requested subset of the old centers. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open BiranII.NativeOfficialOrdinaryMarkedWeightedEuler
open BiranII.OriginalProjectiveBaseLineFinite
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

private theorem raised_corner_euler_arithmetic
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    (χ₀ : ℤ) (nV T : ι → ℕ) (J : Finset ι) :
    let χ := χ₀ - ∑ i, (T i : ℤ)
    let a (i : ι) : ℤ := (T i : ℤ) - tri (nV i)
    let w (i : ι) := nV i + if i ∈ J then 1 else 0
    χ₀ - (jetLength w : ℤ) = outerEuler χ nV a J := by
  classical
  intro χ a w
  have hOut : (∑ i ∈ Finset.univ \ J, (tri (w i) : ℤ)) =
      ∑ i ∈ Finset.univ \ J, (tri (nV i) : ℤ) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [w,(Finset.mem_sdiff.mp hi).2]
  have hIn : (∑ i ∈ J, (tri (w i) : ℤ)) =
      ∑ i ∈ J, ((tri (nV i) : ℤ) + ((nV i : ℤ)+1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [w,ite_eq_left hi,tri_step,Nat.cast_add,Nat.cast_one]
    ring
  have hw := Finset.sum_sdiff (f := fun i => (tri (w i) : ℤ)) (Finset.subset_univ J)
  rw [hOut,hIn] at hw
  simp only [Finset.sum_add_distrib] at hw
  have hT := Finset.sum_sdiff (f := fun i => (T i : ℤ)) (Finset.subset_univ J)
  unfold outerEuler
  change χ₀ - (jetLength w : ℤ) =
    χ₀ - (∑ i, (T i : ℤ)) +
      (∑ i ∈ Finset.univ \ J, ((T i : ℤ) - tri (nV i))) -
      ∑ i ∈ J, ((nV i : ℤ)+1-((T i : ℤ)-tri (nV i)))
  rw [jetLength,Nat.cast_sum]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  omega

theorem actual_original_outer_all_corner_euler
    {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (π : Y ⟶ Spec (.of k)) [IsProper π] [SmoothOfRelativeDimension 2 π]
    (hProj : let _ : Y.Over (Spec (.of k)) := ⟨π⟩; Y.IsProjectiveOver k)
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    (p : ι → (Spec (.of k) ⟶ Y))
    (hp : ∀ i, p i ≫ π = 𝟙 (Spec (.of k)))
    (inj : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k)))
    (D₀ : InvertibleSheaf Y) (nV T : ι → ℕ) :
    let I : Y.IdealSheafData := ⨅ i, (p i).ker
    let β := I.blowupToBase
    let _ : Y.Over (Spec (.of k)) := ⟨π⟩
    let _ : I.blowup.Over (Spec (.of k)) := ⟨β ≫ π⟩
    let χ₀ : ℤ := (Module.finrank k (Cohomology D₀.obj 0) : ℤ) -
      (Module.finrank k (Cohomology D₀.obj 1) : ℤ) +
      (Module.finrank k (Cohomology D₀.obj 2) : ℤ)
    let χ := χ₀ - ∑ i, (T i : ℤ)
    let a (i : ι) : ℤ := (T i : ℤ) - tri (nV i)
    ∀ J : Finset ι,
      let K : Y.IdealSheafData := ∏ i, (p i).ker ^ (nV i + if i ∈ J then 1 else 0)
      let L := siteTensor ((Scheme.Modules.pullback β).obj D₀.obj) (K.comap β).sheaf
      (∀ q : ℕ, Module.Finite k (Cohomology L q)) ∧
      (∀ q : ℕ, Nonempty (Cohomology L (q+2) ≃ₗ[k] Cohomology D₀.obj (q+2))) ∧
      (∀ N : ℕ, eulerCharBelow k I.blowup L (N+3) = outerEuler χ nV a J) := by
  classical
  intro I β overY overX χ₀ χ a J K L
  let _ : Y.Over (Spec (.of k)) := overY
  let _ : I.blowup.Over (Spec (.of k)) := overX
  have hFr := EPI.ExtRow.Thickening.frames_line D₀
  have hHigher := actual_original_smooth_projective_surface_line_higher_zero
    k π inferInstance D₀.obj hFr hProj
  have hχ (N : ℕ) : eulerCharBelow k Y D₀.obj (N+3) = χ₀ := by
    induction N with
    | zero =>
      change eulerCharBelow k Y D₀.obj (2+1) = _
      rw [eulerCharBelow_succ,eulerCharBelow_two]
      norm_num [χ₀]
    | succ N ih =>
      change eulerCharBelow k Y D₀.obj ((N+3)+1) = χ₀
      let _ : Subsingleton (Cohomology D₀.obj (N+3)) := hHigher N
      have hz : Module.finrank k (Cohomology D₀.obj (N+3)) = 0 :=
        Module.finrank_zero_of_subsingleton
      rw [eulerCharBelow_succ,ih,hz,Nat.cast_zero,mul_zero,add_zero]
  have hNe := actual_original_surface_off_finite_marks_nonempty π p hp inj
  let w (i : ι) := nV i + if i ∈ J then 1 else 0
  have e := actual_native_official_ordinary_marked_weighted_euler π p hp inj hNe D₀.obj hFr w
  refine ⟨e.2.1,e.2.2.1,?_⟩
  intro N
  have hE : eulerCharBelow k I.blowup L (N+3) =
      eulerCharBelow k Y D₀.obj (N+3) - (jetLength w : ℤ) := e.2.2.2 (N+1)
  rw [hχ] at hE
  exact hE.trans (raised_corner_euler_arithmetic χ₀ nV T J)

end
end BiranII.JointOrdinary
