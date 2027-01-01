import BiranIIActualOriginalProjectedMinimumSubquadraticIffComponents
import BiranIIActualOriginalOrdinaryNativeNefAt
import BiranIIRenamePlane

/-! Both assertions of original Corollary 4.7 on the exact same
finite marked combined ordinary plane and all original inner
components. The only still necessary actual outer-model readback
is hOut, from the native two-stage outer blowup of Section 2.
The real nef tests here are literal native Chow tests on each
of the marked blowups, not abstract lattice inequalities. The
fixed reindex e changes names only and uses rename_ker. -/
namespace BiranII.JointGluing
open Filter Topology Module LinearMap
open BiranII.JointOrdinary
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_original_fixed_and_minimum_subquadratic_iff_native_component_nef
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {A B : Type u} [Fintype A] [Fintype B] [DecidableEq B]
    {J : B → Type u} (F : ∀ i, Finset (J i)) [∀ i, Nonempty (F i)]
    (s₁ : B → ℕ) (e : ∀ i, Fin (s₁ i) ≃ F i)
    {s : ℕ} (σ : A ⊕ B ≃ Fin s)
    (P : Fin s → K × K) (hP : Function.Injective P)
    (p : ∀ i,J i → K × K)
    (hp : ∀ i, Function.Injective (fun t : F i => p i t.val))
    (R : ℕ → ℝ) (d : ℕ → ℕ) (a : ℕ → A → ℕ) (n : ℕ → ∀ i,J i → ℕ)
    (k : ℕ → B → ℕ) (u₀ : A → ℝ) (u₁ : ∀ i,F i → ℝ)
    (hR : Tendsto R atTop atTop)
    (hd : Tendsto (fun j => (d j : ℝ)/R j) atTop (𝓝 1))
    (ha : ∀ i, Tendsto (fun j => (a j i : ℝ)/R j) atTop (𝓝 (u₀ i)))
    (hn : ∀ i (t : F i), Tendsto (fun j => (n j i t.val : ℝ)/R j) atTop (𝓝 (u₁ i t)))
    (hu₁ : ∀ i t, 0 < u₁ i t)
    (hUnit : (∑ i,u₀ i^2) + (∑ i,∑ t,u₁ i t^2) = 1)
    (V : ℕ → Type u) [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    [∀ j, FiniteDimensional K (V j)]
    (r : ∀ j i, V j →ₗ[K] Layer K (k j i))
    (g : ∀ j i, Layer K (k j i) ≃ₗ[K] Layer K (k j i)) (bnd : ℕ → ℤ)
    (hMin : ∀ j, projectedMinimum F (n j) p (k j) (r j) (bnd j))
    (hOut : ∀ j, finrank K (V j) =
      planeDim (fun t => Sum.elim (a j) (k j) (σ.symm t)) P (d j+1)) :
    let lam (i : B) := Real.sqrt (∑ t,u₁ i t^2)
    let w (t : Fin s) := Sum.elim u₀ lam (σ.symm t)
    let v (i : B) (t : Fin (s₁ i)) := u₁ i (e i t)/lam i
    let x (j : ℕ) (i : B) := Real.sqrt (∑ t : F i,(n j i t.val : ℝ)^2)
    let Good := (∀ i, Tendsto (fun j => ((k j i : ℝ)-x j i)/R j) atTop (𝓝 0)) ∧
      originalOrdinaryNativeNefAt P w ∧
      ∀ i, originalOrdinaryNativeNefAt (fun t : Fin (s₁ i) => p i (e i t).val) (v i)
    let M (j : ℕ) := fixedSeamDimension (k j) (fun i (t : F i) => n j i t.val)
      (fun i (t : F i) => p i t.val) (r j) (g j)
    (Tendsto (fun j => (M j : ℝ)/(R j)^2) atTop (𝓝 0) ↔ Good) ∧
      (Tendsto (fun j => (bnd j : ℝ)/(R j)^2) atTop (𝓝 0) ↔ Good) := by
  classical
  intro lam w v x Good _M
  let NN (j : ℕ) (i : B) (t : F i) := n j i t.val
  let PP (i : B) (t : F i) := p i t.val
  let mF (j : ℕ) (t : Fin s) := Sum.elim (a j) (k j) (σ.symm t)
  let nI (j : ℕ) (i : B) : Fin (s₁ i) → ℕ := NN j i ∘ e i
  let pI (i : B) : Fin (s₁ i) → K × K := PP i ∘ e i
  let H₀ (j : ℕ) := planeDim (mF j) P (d j+1)
  let H₁ (j : ℕ) (i : B) := planeDim (NN j i) (PP i) (k j i+1)
  let Near : Prop := ∀ i, Tendsto (fun j => ((k j i : ℝ)-x j i)/R j) atTop (𝓝 0)
  have hBlock (i : B) :=
    BiranII.original_positive_block_norm_direction R (fun j => NN j i) (u₁ i) hR (hu₁ i) (hn i)
  have hLam (i : B) : 0 < lam i := (hBlock i).1
  have hRate (i : B) : Tendsto (fun j => x j i/R j) atTop (𝓝 (lam i)) := (hBlock i).2.1
  have hX (i : B) : Tendsto (fun j => x j i) atTop atTop := (hBlock i).2.2.1
  have hV (i : B) (t : Fin (s₁ i)) :
      Tendsto (fun j => (nI j i t : ℝ)/x j i) atTop (𝓝 (v i t)) :=
    (hBlock i).2.2.2.1 (e i t)
  have hVUnit (i : B) : (∑ t,v i t^2)=1 := by
    calc
      _ = ∑ t : F i,(u₁ i t/lam i)^2 :=
        Equiv.sum_comp (e i) (fun t : F i => (u₁ i t/lam i)^2)
      _ = 1 := (hBlock i).2.2.2.2
  have hWSq : (∑ t,w t^2)=1 := by
    rw [← σ.sum_comp (fun t => w t^2),Fintype.sum_sum_type]
    simp only [w,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    have hS : (∑ i,lam i^2) = ∑ i,∑ t,u₁ i t^2 :=
      Finset.sum_congr rfl (fun i _ =>
        Real.sq_sqrt (Finset.sum_nonneg (fun t _ => sq_nonneg (u₁ i t))))
    rw [hS]
    exact hUnit
  have hNearTests (hNear : Near) :
      (Tendsto (fun j => (H₀ j : ℝ)/(R j)^2) atTop (𝓝 0) ↔
        originalOrdinaryNativeNefAt P w) ∧
      ∀ i, (Tendsto (fun j => (H₁ j i : ℝ)/(x j i)^2) atTop (𝓝 0) ↔
        originalOrdinaryNativeNefAt (pI i) (v i)) := by
    have hTwist (i : B) : Tendsto (fun j => (k j i : ℝ)/R j) atTop (𝓝 (lam i)) := by
      simpa only [sub_div,sub_add_cancel,zero_add] using (hNear i).add (hRate i)
    have hW (t : Fin s) : Tendsto (fun j => (mF j t : ℝ)/R j) atTop (𝓝 (w t)) := by
      cases ht : σ.symm t with
      | inl i => simpa [mF,w,ht] using ha i
      | inr i => simpa [mF,w,ht] using hTwist i
    refine ⟨actual_original_ordinary_plane_subquadratic_iff_native_nefAt
      P hP w R d mF hR hd hW hWSq,?_⟩
    intro i
    have hD : Tendsto (fun j => (k j i : ℝ)/x j i) atTop (𝓝 1) := by
      have hh := (hTwist i).div (hRate i) (hLam i).ne'
      rw [div_self (hLam i).ne'] at hh
      refine hh.congr' ?_
      filter_upwards [hR.eventually (eventually_gt_atTop 0)] with j hj
      exact div_div_div_cancel_right₀ hj.ne' _ _
    have hh := actual_original_ordinary_plane_subquadratic_iff_native_nefAt
      (pI i) ((hp i).comp (e i).injective) (v i) (fun j => x j i)
      (fun j => k j i) (fun j => nI j i) (hX i) hD (hV i) (hVUnit i)
    have hSame (j : ℕ) : planeDim (nI j i) (pI i) (k j i+1) = H₁ j i := by
      change planeDim (NN j i ∘ e i) (PP i ∘ e i) (k j i+1) =
        planeDim (NN j i) (PP i) (k j i+1)
      unfold planeDim
      rw [BiranII.rename_ker]
    have hEq : (fun j => (planeDim (nI j i) (pI i) (k j i+1) : ℝ)/(x j i)^2) =
        (fun j => (H₁ j i : ℝ)/(x j i)^2) := by
      funext j
      rw [hSame j]
    rw [hEq] at hh
    exact hh
  have hReplace :
      (Near ∧ Tendsto (fun j => (H₀ j : ℝ)/(R j)^2) atTop (𝓝 0) ∧
        ∀ i, Tendsto (fun j => (H₁ j i : ℝ)/(x j i)^2) atTop (𝓝 0)) ↔ Good := by
    constructor
    · rintro ⟨hNear,hOuter,hInner⟩
      exact ⟨hNear,(hNearTests hNear).1.mp hOuter,fun i => ((hNearTests hNear).2 i).mp (hInner i)⟩
    · rintro ⟨hNear,hOuter,hInner⟩
      exact ⟨hNear,(hNearTests hNear).1.mpr hOuter,fun i => ((hNearTests hNear).2 i).mpr (hInner i)⟩
  have hA := actual_original_fixed_matching_subquadratic_iff_components
    (J := fun i => ↥(F i)) σ P PP R d a NN k u₀ u₁
    hR hd ha hn hu₁ hUnit V r g hOut
  have hB := actual_original_projected_minimum_subquadratic_iff_components
    F σ P p R d a n k u₀ u₁ hR hd ha hn hu₁ hUnit V r bnd hMin hOut
  exact ⟨hA.trans hReplace,hB.trans hReplace⟩

end
end BiranII.JointGluing
