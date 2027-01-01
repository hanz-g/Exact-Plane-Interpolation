import EPIPaperICommonFirstRankUnpointedUpper

/-! I, §§7.5–8.1. The flagged special sections inject into the image of polynomial solutions by restriction to the marking. This suffices for the generic upper estimate. -/

namespace EPI.FastChain.SecondRank
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (openAlgebra write flag nested)
open FirstRank LineCover EPI.Moment
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {U : X.Opens}
  {M : X.Modules} {m : ℕ} {w : ℕ → ℕ}
attribute [local instance] openAlgebra

section
/-! I, §8.1. A section satisfying the flag is detected in the linear evaluation of the polynomial kernel on the marked open. -/
variable [X.Over (Spec (.of K))] {D : Frame M U (Fin (m+1))}
    {V : ModuleCat.{u} Γ(X,U)} {P Q : Module.Basis Bool Γ(X,U) V}
    {φ : Polynomial K →+* Γ(X,U)} {c : Γ(X,U)ˣ}
    {B : Type u} [AddCommGroup B] [Module K B]

def restriction (K : Type u) [Field K] [X.Over (Spec (.of K))]
    (D : Frame M U (Fin (m+1))) : Γ(M,⊤) →ₗ[K] (Fin (m+1) → Γ(X,U)) where
  toFun := inFrame D
  map_add' s t := by
    unfold inFrame
    erw [map_add,map_add]
  map_smul' a t := by
    funext i
    change D.equivFun (M.presheaf.map U.leTop.op (baseRingToGlobalSections K X a • t)) i =
      X.presheaf.map U.leTop.op (baseRingToGlobalSections K X a) * inFrame D t i
    erw [M.map_smul,_root_.map_smul,Pi.smul_apply,smul_eq_mul]
    rfl

theorem reframe_read {s : Γ(M,⊤)} {p : ℕ → Polynomial K}
    (h : displays D P Q φ c s p) :
    restriction K (reframe D P Q) s = fun i => (c:Γ(X,U)) * φ (p i.val) := by
  change inFrame (reframe D P Q) s = _
  rw [inFrame,reframe,Module.Basis.equivFun_ofEquivFun]
  exact (write P m).symm_apply_eq.mpr h.symm

def evaluate (h : ∀ a : K, φ (Polynomial.C a) = algebraMap K Γ(X,U) a)
    (c : Γ(X,U)ˣ) (f : Fin (m+1) → B →ₗ[K] Polynomial K) :
    B →ₗ[K] (Fin (m+1) → Γ(X,U)) where
  toFun x i := (c:Γ(X,U)) * φ (f i x)
  map_add' x y := by funext i; simp only [map_add,mul_add,Pi.add_apply]
  map_smul' a v := by
    funext i
    change _ = a • ((c:Γ(X,U)) * φ (f i v))
    rw [_root_.map_smul,Polynomial.smul_eq_C_mul,map_mul,h,Algebra.smul_def,mul_left_comm]
end

section
/-! I, §8.1. Every marked section belongs to the image of the Taylor kernel, independently of the gluing scalars. -/
variable [X.Over (Spec (.of K))] {D : Frame M U (Fin (m+1))}
    {V : ModuleCat.{u} Γ(X,U)} {P Q : Module.Basis Bool Γ(X,U) V}
    {φ : Polynomial K →+* Γ(X,U)} {c : Γ(X,U)ˣ}
    {B : Type u} [AddCommGroup B] [Module K B]

/-- Only inclusion in the evaluated Taylor kernel is used in the upper estimate. -/
def Reads (f : Fin (m+1) → B →ₗ[K] Polynomial K) (w : ℕ → ℕ)
    (poles : (ℕ → Polynomial K) → Prop) : Prop :=
  ∀ p, poles p → AtMark.{u} m p w → ∃ v, ∀ i, f i v = p i.val

theorem special_image [IsDomain Γ(X,U)] {poles : (ℕ → Polynomial K) → Prop}
    {f : Fin (m+1) → B →ₗ[K] Polynomial K}
    (read : Reads f w poles)
    (h : ∀ a : K, φ (Polynomial.C a) = algebraMap K Γ(X,U) a)
    (x : φ Polynomial.X ≠ 0) (u : ¬ IsUnit (φ Polynomial.X))
    (e : Q.repr (P true - P false) true ∈ Ideal.span {φ Polynomial.X} ^ 3)
    (expansion : ∀ s : Γ(M,⊤), ∃ p, poles p ∧ displays D P Q φ c s p)
    (s : Γ(M,⊤)) (jet : inFrame D s ∈ flag (Ideal.span {φ Polynomial.X}) w m) :
    restriction K (reframe D P Q) s ∈ LinearMap.range (evaluate h c f) := by
  obtain ⟨p,hp,a⟩ := expansion s
  obtain ⟨v,l⟩ := read p hp
    ⟨_,inferInstance,inferInstance,φ,V,P,Q,c,inFrame D s,x,u,e,a,jet⟩
  refine ⟨v,?_⟩
  rw [reframe_read a]
  funext i
  exact congrArg (fun y => (c:Γ(X,U)) * φ y) (l i)
end

section
/-! I, §§7.5–8.1. Specialize directly into the image of the Taylor kernel, using the same marked coefficients as in the first test. -/
variable {Y C : Scheme.{u}} {V : X.Modules} {g : Y ⟶ X} {i : C ⟶ X}
    [X.Over (Spec (.of (PowerSeries K)))]
    [SmoothOfRelativeDimension 1 (U.ι ≫ (X ↘ Spec (.of (PowerSeries K))))]
    [C.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of (PowerSeries K)))]
    [V.IsFinitePresentation]
    {L : Type u} [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]
    [Y.Over (Spec (.of L))]
    (a : IsPullback i (C ↘ Spec (.of K)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
    (b : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))))
    {σ : Spec (.of (PowerSeries K)) ⟶ X} (sσ : σ ≫ (X ↘ Spec (.of (PowerSeries K))) = 𝟙 _)
    (inside : ⊤ ≤ σ ⁻¹ᵁ U) (cart : σ.ker.IsEffectiveCartier)
variable [IsDomain Γ(C,i ⁻¹ᵁ U)] {φ : Polynomial K →+* Γ(C,i ⁻¹ᵁ U)}
    {c : Γ(C,i ⁻¹ᵁ U)ˣ} {W : ModuleCat.{u} Γ(C,i ⁻¹ᵁ U)}
    {P Q : Module.Basis Bool Γ(C,i ⁻¹ᵁ U) W} {poles : (ℕ → Polynomial K) → Prop}
include a b sσ inside cart
variable {B : Type u} [AddCommGroup B] [Module K B] [Module.Finite K B]

set_option maxRecDepth 5700 in
theorem generic_upper (D : RelativeFrame g i V U m) {x : Γ(X,U)}
    (ht : σ.ker.ideal ⟨U,D.aff⟩ = Ideal.span {x})
    (h : Specialization.DenseDetection ((pullback i).obj V) (i ⁻¹ᵁ U))
    {f : Fin (m+1) → B →ₗ[K] Polynomial K}
    (read : Reads f w poles)
    (base : ∀ t : K, φ (Polynomial.C t) = algebraMap K Γ(C,i ⁻¹ᵁ U) t)
    (hx : φ Polynomial.X ≠ 0) (hu : ¬ IsUnit (φ Polynomial.X))
    (he : (σ.ker.comap i).ideal ⟨i ⁻¹ᵁ U,D.sp⟩ = Ideal.span {φ Polynomial.X})
    (hd : Q.repr (P true - P false) true ∈ ((σ.ker.comap i).ideal ⟨i ⁻¹ᵁ U,D.sp⟩)^3)
    (hp : ∀ s : Γ((pullback i).obj V,⊤), ∃ p, poles p ∧ displays D.closed P Q φ c s p)
    (J : Submodule L Γ((pullback g).obj V,⊤)) (test : ∀ y ∈ J, D.Test σ.ker w y) :
    Module.finrank L J ≤ Module.finrank K B := by
  have := Specialization.regular_from_special a D.aff D.frame h
  let r := restriction K (reframe D.closed P Q)
  have inj : Function.Injective r := fun _ _ e => dense_read (D:=reframe D.closed P Q) h e
  have q : ∀ s, D.Reduction σ.ker w s → r s ∈ LinearMap.range (evaluate base c f) := by
    intro s y
    unfold RelativeFrame.Reduction at y
    rw [he] at y hd
    exact special_image read base hx hu hd hp s y
  exact (RelativeFrame.limit a b sσ inside cart D ht J test _ r inj q).2.trans
    (LinearMap.finrank_range_le _)
end

section
/-! I, §8.1. The polynomial lifts to the full Taylor kernel for either numerical model. -/
open EPI.Moment.Rotation.Wide
variable {z : Fin 3 → K} {E : ℤ}

theorem reads_equal {d r : ℕ} (t : EPI.Moment.Rotation.Model d r)
    (hz : Function.Injective z) (nz : ∀ i, z i ≠ 0) :
    Reads (B:=EqualRay.Space t z E) (m:=t.r.n) (fun i => EqualRay.read t z E (EqualRay.columnIndex t i))
      (EqualRay.weight t) (EqualRay.PoleBounds t z E) := by
  intro p hp mark
  obtain ⟨v,h,_⟩ := (EqualRay.kernel_iff hz nz).mp ⟨hp,EqualRay.atMark_iff.mp mark⟩
  exact ⟨v,fun i => h (EqualRay.columnIndex t i)⟩

theorem reads_varied (r : Series)
    (hz : Function.Injective z) (nz : ∀ i, z i ≠ 0)
    (mono : Monotone w) (step : ∀ i, w (i+1) ≤ w i+3)
    (q : ∀ i, i < r.a → r.q i = w (r.n-i))
    (pos : 0 < r.a) :
    Reads (B:=Kernel r z E) (m:=r.n) (fun i => cleared r z E ⟨i.val,by have := i.isLt; unfold Series.n at *; omega⟩)
      w (FourBounds r z E) := by
  intro p hp mark
  obtain ⟨v,h⟩ := hp.kernel hz nz (mark.jets mono step q)
  refine ⟨v,fun i => h ⟨i.val,?_⟩⟩
  have := i.isLt
  unfold Series.n at *
  omega
end

end
end EPI.FastChain.SecondRank
