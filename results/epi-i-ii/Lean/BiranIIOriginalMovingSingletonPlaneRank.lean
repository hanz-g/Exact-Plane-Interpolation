import BiranIIOriginalOrdinarySingletonGlobalPolynomialKernel
import BiranIIActualNativeMovingDirectionSpecializationUpper
import EPI.EndpointPolynomial

/-! Original §11.1 ordinary singleton movement through its actual original
point, even when another proper mark has the same first coordinate.
Use the empty roster solely to realize the full bounded plane section
space and actual ordinary affine chart. The fixed *original* other
proper and near orders form its subspace V; the actual moving fat
restriction on V is exactly the original marked plane system for every
t and every order. Thus the native derivative rank and native rank
specialization apply without reordering the original blown-up surface. -/
namespace BiranII.OriginalMovingSingletonPlaneRank
open AlgebraicGeometry CategoryTheory Scheme.Modules LinearMap
open EPIOneMarkedRees EPI.PolynomialJet
open EPI.Quartet EPI.Quartet.Cluster
open BiranII
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.NativeGlobalSelectedDirectionSectionRank
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalOrdinarySingletonOffCenter
open BiranII.OriginalOrdinarySingletonGlobalFrame
open BiranII.OriginalOrdinarySingletonGlobalPolynomialKernel
open BiranII.NativeMovingDirectionSpecializationUpper
open BiranII.NativeClosedLineDiagram BiranII.NativeWeightedLineKernel
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] {I : Type w} {J : Type z}
attribute [local instance] MvPolynomial.gradedAlgebra

def actualOriginalMovingSingletonProper (p : I ⊕ J → k × k) (chosen : I)
    (t : k) : I ⊕ J → k × k := by
  classical
  exact Sum.elim (fun i => if i=chosen then ((p (.inl chosen)).1,t) else p (.inl i))
    (fun j => p (.inr j))

def actualOriginalMovingSingletonOrder (n : I → ℕ) (chosen : I) (r : ℕ) :
    I → ℕ := by
  classical
  exact fun i => if i=chosen then r else n i

/-- Exact original polynomial subspace with the selected singleton
removed from the orders, but no other proper or near condition removed. -/
theorem actual_original_moving_singleton_series_iff [CharZero k]
    (p : I ⊕ J → k × k) (o : J → Cluster k) (chosen : I)
    (n : I → ℕ) (w : J → Orders) (D r : ℕ) (t : k) (f : R k) :
    f ∈ EPI.Endpoint.series (actualOriginalMovingSingletonProper p chosen t)
        (actualOriginalMovingSingletonOrder n chosen r) o w (D+1) ↔
      f ∈ EPI.Endpoint.series p (actualOriginalMovingSingletonOrder n chosen 0) o w (D+1) ∧
        f ∈ markedIdeal ((p (.inl chosen)).1,t)^r := by
  classical
  rw [EPI.Endpoint.mem_series,EPI.Endpoint.mem_series]
  constructor
  · rintro ⟨hd,hOrd,hNear⟩
    refine ⟨⟨hd,?_,hNear⟩,?_⟩
    · intro i
      by_cases hi : i=chosen
      · subst i
        simp [actualOriginalMovingSingletonOrder,Ideal.one_eq_top]
      · simpa only [actualOriginalMovingSingletonProper,actualOriginalMovingSingletonOrder,
          Sum.elim_inl,ite_eq_right hi] using hOrd i
    · simpa only [actualOriginalMovingSingletonProper,actualOriginalMovingSingletonOrder,
        Sum.elim_inl,ite_eq_left rfl,ite_true] using hOrd chosen
  · rintro ⟨⟨hd,hOrd,hNear⟩,hMove⟩
    refine ⟨hd,?_,hNear⟩
    intro i
    by_cases hi : i=chosen
    · subst i
      simpa only [actualOriginalMovingSingletonProper,actualOriginalMovingSingletonOrder,
        Sum.elim_inl,ite_eq_left rfl,ite_true] using hMove
    · simpa only [actualOriginalMovingSingletonProper,actualOriginalMovingSingletonOrder,
        Sum.elim_inl,ite_eq_right hi] using hOrd i

theorem actual_original_moving_singleton_plane_rank [CharZero k]
    (p : I ⊕ J → k × k) (o : J → Cluster k) (chosen : I)
    (n : I → ℕ) (w : J → Orders) (D h : ℕ) :
    let F (t : k) (r : ℕ) :=
      EPI.Endpoint.dimensions (actualOriginalMovingSingletonProper p chosen t)
        (actualOriginalMovingSingletonOrder n chosen r) o w (D+1)
    ∃ z : Polynomial k, z ≠ 0 ∧ ∀ t : k, z.eval t ≠ 0 →
      2*F t (h+1) ≤ F t h + F t (h+2) + 1 ∧
      F t h ≤ EPI.Endpoint.dimensions p (actualOriginalMovingSingletonOrder n chosen h) o w (D+1) := by
  classical
  intro F
  let p₀ : Empty → k × k := Empty.elim
  have hp₀ : Function.Injective p₀ := by intro i; exact i.elim
  let I₀ := originalFiniteProjectiveCenter p₀
  let Y := I₀.blowup
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨BiranII.OriginalMovingDirectionGlobalSelectedPivot.originalGlobalFirstGround p₀⟩
  let a := (p (.inl chosen)).1
  let t₀ := (p (.inl chosen)).2
  let s := ordinarySingletonSeparator p₀
  have hs : MvPolynomial.eval (markCoordinate (a,0)) s ≠ 0 := by
    simp [s,ordinarySingletonSeparator]
  obtain ⟨v,hOpen,hPB,hComp⟩ :=
    actual_original_ordinary_singleton_off_center_lift p₀ hp₀ a
  let _ : IsOpenImmersion v := hOpen
  have hGround := actual_original_ordinary_singleton_lift_over_ground p₀ a v hComp
  let L := originalFiniteProjectiveWeightedLine p₀ (fun _ => 0) (D : ℤ)
  obtain ⟨_hFrame,hFinite⟩ :=
    actual_original_finite_projective_weighted_line_frames_and_finite p₀ hp₀ (fun _ => 0) D
  let _ : Module.Finite k Γ(L,⊤) := hFinite
  obtain ⟨eL⟩ :=
    actual_original_ordinary_singleton_weighted_frame p₀ a v hComp (fun _ => 0) D
  obtain ⟨E,_hRead,hNull⟩ :=
    actual_original_ordinary_singleton_global_polynomial_kernel p₀ hp₀ (fun _ => 0) D a hs v hPB hComp
  let g : Γ(L,⊤) →ₗ[k] R k :=
    (polynomial k (D+1)).comp ((LinearMap.ker (atSites (fun _ : Empty => 0) p₀ (D+1))).subtype.comp E.toLinearMap)
  have hg : Function.Injective g :=
    (polynomial_injective k (D+1)).comp (Subtype.val_injective.comp E.injective)
  let W := EPI.Endpoint.series p (actualOriginalMovingSingletonOrder n chosen 0) o w (D+1)
  let V := W.comap g
  let _ : Module.Finite k V := inferInstance
  have hW : W ≤ LinearMap.range g := by
    intro f hf
    have hd : f.totalDegree ≤ D := by
      obtain ⟨hdeg,_hOrd,_hNear⟩ :=
        (EPI.Endpoint.mem_series p (actualOriginalMovingSingletonOrder n chosen 0) o w (D+1) f).mp hf
      rcases hdeg with rfl|hdeg
      · simp
      · exact Nat.lt_succ_iff.mp hdeg
    have hf' : f ∈ LinearMap.range (polynomial k (D+1)) := by
      rw [polynomial_range,MvPolynomial.mem_restrictTotalDegree]
      exact hd
    obtain ⟨c,hc⟩ := hf'
    have hker : c ∈ LinearMap.ker (atSites (fun _ : Empty => 0) p₀ (D+1)) := by
      apply LinearMap.mem_ker.mpr
      funext i
      exact i.elim
    let σ := E.symm ⟨c,hker⟩
    refine ⟨σ,?_⟩
    change polynomial k (D+1) (E σ).val = f
    simpa only [σ,LinearEquiv.apply_symm_apply] using hc
  have hDim (t : k) (r : ℕ) :
      Module.finrank k (nativeActualSelectedDirectionSubspaceKernel (a,0) 0 s hs v L V r t) = F t r := by
    let Z := EPI.Endpoint.series (actualOriginalMovingSingletonProper p chosen t)
      (actualOriginalMovingSingletonOrder n chosen r) o w (D+1)
    let B := nativeActualSelectedDirectionSubspaceKernel (a,0) 0 s hs v L V r t
    have hMem (σ : V) : σ ∈ B ↔ g σ.val ∈ Z := by
      have hR : σ ∈ B ↔ g σ.val ∈ markedIdeal (a,t)^r := by
        change (nativePushPullLineUnit
          ((originalOrdinarySingletonMark p₀ a hs v t).ker^r).subschemeι L).app ⊤ σ.val = 0 ↔ _
        exact hNull t r σ.val
      rw [hR]
      exact ((actual_original_moving_singleton_series_iff p o chosen n w D r t (g σ.val)).trans
        (and_iff_right σ.property)).symm
    let z : B →ₗ[k] Z := ((g.comp V.subtype).comp B.subtype).codRestrict Z
      (fun σ => (hMem σ.val).mp σ.property)
    have hz : Function.Bijective z := by
      constructor
      · intro x y he
        apply Subtype.ext
        apply Subtype.ext
        apply hg
        exact congrArg (fun v : Z => v.val) he
      · intro f
        have hf := (actual_original_moving_singleton_series_iff p o chosen n w D r t f.val).mp f.property
        obtain ⟨σ,hσ⟩ := hW hf.1
        let σV : V := ⟨σ,by
          change g σ ∈ W
          rw [hσ]
          exact hf.1⟩
        let σB : B := ⟨σV,(hMem σV).mpr (by
          change g σ ∈ Z
          rw [hσ]
          exact f.property)⟩
        exact ⟨σB,Subtype.ext hσ⟩
    exact (LinearEquiv.ofBijective z hz).finrank_eq
  obtain ⟨P,hP,_hEx,hConv⟩ :=
    actual_native_global_selected_direction_subspace_convex (a,0) 0 s hs v hGround L eL V h
  obtain ⟨Q,hQ,hUpper⟩ :=
    actual_native_global_selected_direction_subspace_specialization_upper (a,0) 0 s hs v hGround L eL V h t₀
  have hQ' : Q ≠ 0 := fun he => hQ (by rw [he,Polynomial.eval_zero])
  refine ⟨P*Q,mul_ne_zero hP hQ',?_⟩
  intro t ht
  have hPQ : P.eval t*Q.eval t ≠ 0 := by simpa only [Polynomial.eval_mul] using ht
  have hC := hConv t (left_ne_zero_of_mul hPQ)
  have hU := hUpper t (right_ne_zero_of_mul hPQ)
  rw [hDim t (h+1),hDim t h,hDim t (h+2)] at hC
  rw [hDim t h,hDim t₀ h] at hU
  have hOld : actualOriginalMovingSingletonProper p chosen t₀ = p := by
    funext b
    rcases b with i|j
    · by_cases hi : i=chosen
      · subst i
        simp [actualOriginalMovingSingletonProper,t₀]
      · simp [actualOriginalMovingSingletonProper,hi]
    · rfl
  change F t h ≤ EPI.Endpoint.dimensions (actualOriginalMovingSingletonProper p chosen t₀)
    (actualOriginalMovingSingletonOrder n chosen h) o w (D+1) at hU
  rw [hOld] at hU
  exact ⟨hC,hU⟩

end
end BiranII.OriginalMovingSingletonPlaneRank
