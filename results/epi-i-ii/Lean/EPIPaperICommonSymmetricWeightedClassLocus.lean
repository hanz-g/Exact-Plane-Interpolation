import EPIPaperICommonSymmetricWeightedUpper
import EPIPaperICommonSymmetricRowInjection

/-! Openness of weighted rank bounds on the original extension space without fixing a representative -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace
open CategoryTheory.Limits
open Branch Scheme.IdealSheafData IsLocalRing
variable {K : Type u} [Field K] [X.Over (Spec (.of K))] {J : X.IdealSheafData}
attribute [local instance] openAlgebra
open Filter
variable (P : J.IsEffectiveCartier)
open Hartogs
variable {Y : Scheme.{u}} (g : Y ⟶ X)
attribute [local instance] globalSectionsBaseModule
variable {B : Type u} [AddCommGroup B] [Module K B]
open Module
open EPI.NativeMatchedPoleFirstOrder
variable {M : InvertibleSheaf X}
  (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj)
  (I : X.IdealSheafData) (o : Spec (.of K) ⟶ X)
open TauCeti.AlgebraicGeometry
attribute [local instance 2100] Field.toCommRing
open EPI.NativeProjectedClosedJet EPI.NativeClosedBundleSectionKernel
variable {A : X.Modules}
  (D : EPI.ExtRow A T) (b c : V ⟶ T)
open Lift (first)
open TauCeti.AlgebraicGeometry.Scheme.Modules

open EPI.ActualNormalConnecting
open EPI.ActualNormalConnecting.LineExtension
attribute [local instance] cohomologyBaseModule
variable (E : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) T)
  (u v : M.obj ⟶ T)
open EPI.Incidence.Coble.CurveEuler
open AffineParameters
variable {σ : Type} (a : σ → K)
attribute [local instance 2100] AffineParameters.zariski
variable (L : InvertibleSheaf X) (w : ℕ → ℕ) (m : ℕ)
variable [IsProper (X ↘ Spec (.of K))]

section
/-! The dimension of a weighted symmetric power depends only on the extension class -/
theorem row_quasi (M : InvertibleSheaf X) (S : LineExtension.Rows M) : S.E.IsQuasicoherent :=
  row_qc (M:=M) S.short
attribute [local instance] row_quasi

def weightedDim (K : Type u) [Field K] [X.Over (Spec (.of K))] (M : InvertibleSheaf X)
    (I : X.IdealSheafData) (L : InvertibleSheaf X) (w : ℕ → ℕ) (m : ℕ)
    (S : LineExtension.Rows M) : ℕ :=
  finrank K (sections K S.i S.p I w m L.obj)

variable (K)
theorem dim_mono {S S' : LineExtension.Rows M} (h : S.Same S') :
    weightedDim K M I L w m S ≤ weightedDim K M I L w m S' := by
  obtain ⟨g,i,p⟩ := h
  have := finite_weighted (K:=K) (M:=M) S'.short L I w m
  obtain ⟨e,k⟩ := row_injection K (M:=M) S.short g i p I w m L.obj
  exact LinearMap.finrank_le_finrank_of_injective k

theorem dim_same {S S' : LineExtension.Rows M} (h : S.Same S') :
    weightedDim K M I L w m S = weightedDim K M I L w m S' :=
  le_antisymm (dim_mono K I L w m h) (dim_mono K I L w m h.symm)
end

section
/-! Rank conditions on H¹ with a representative-independent interpretation -/
attribute [local instance] row_quasi

def boundedClass (K : Type u) [Field K] [X.Over (Spec (.of K))] (M : InvertibleSheaf X)
    (I : X.IdealSheafData) (L : InvertibleSheaf X) (w : ℕ → ℕ) (m : ℕ)
    (G : ℕ → Prop) (x : Cohomology M.dual.obj 1) : Prop :=
  ∃ S : LineExtension.Rows M, poleRowClass M S = x ∧ G (weightedDim K M I L w m S)

variable (K)
theorem bounded_iff (G : ℕ → Prop) (S : LineExtension.Rows M) :
    boundedClass K M I L w m G (poleRowClass M S) ↔ G (weightedDim K M I L w m S) := by
  refine ⟨?_,fun h => ⟨S,rfl,h⟩⟩
  rintro ⟨R,e,h⟩
  rwa [← dim_same K I L w m ((same_iff M R S).mpr e)]

theorem weighted_zero (S : LineExtension.Rows M) :
    weightedDim K M I L w m S = 0 ↔ weighted S.i S.p I w m L.obj = ⊥ := by
  have := finite_weighted (K:=K) (M:=M) S.short L I w m
  rw [weightedDim,Submodule.finrank_eq_zero]
  exact ⟨fun h => (Submodule.eq_bot_iff _).mpr fun x hx => (Submodule.eq_bot_iff _).mp h x hx,
    fun h => (Submodule.eq_bot_iff _).mpr fun x hx => (Submodule.eq_bot_iff _).mp h x hx⟩
end

section
/-! The local upper bound for each family through a prescribed pole presentation -/
variable (u₀ : M.obj ⟶ T) (v₀ : σ → (M.obj ⟶ T))

theorem pole_upper [hq : T.IsQuasicoherent] [he : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X E.E]
    (k : Monotone w) (N : Finset σ) :
    ∀ᶠ t in around a,
      weightedDim K M I L w m (E.along (translated u₀ v₀ a N t)) ≤
        weightedDim K M I L w m (E.along u₀) := by
  have h : E.E.IsQuasicoherent := inferInstanceAs ((⟨E.E,he⟩ : InvertibleSheaf X).obj.IsQuasicoherent)
  have c : Presented.covered E M.obj L.obj := Presented.patches E
  exact Presented.upper E u₀ I v₀ a c k m N

theorem via_pole (H : J.IsEffectiveCartier)
    (u₀ : M.obj ⟶ cokernel (canonicalPole H))
    (v₀ : σ → (M.obj ⟶ cokernel (canonicalPole H)))
    (k : Monotone w) (N : Finset σ) :
    ∀ᶠ t in around a,
      weightedDim K M I L w m ((poleRow H).along (translated u₀ v₀ a N t)) ≤
        weightedDim K M I L w m ((poleRow H).along u₀) := by
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (poleRow H).E :=
    (withPole H).property
  exact pole_upper (M:=M) (hq:=Scheme.Modules.isQuasicoherent_cokernel (canonicalPole H)) I (poleRow H) a L w m u₀ v₀ k N
end

section
/-! A single high-pole presentation covers every class and every tangent direction -/
theorem boundedClass.near (H : J.IsEffectiveCartier)
    (ac : Subsingleton (Cohomology ((poleRow H).E ⊗ M.dual.obj) 1))
    (k : Monotone w) {G : ℕ → Prop} (q : Antitone G) (N : Finset σ)
    {x : Cohomology M.dual.obj 1} (h : boundedClass K M I L w m G x)
    (y : σ → Cohomology M.dual.obj 1) :
    ∀ᶠ t in around a,
      boundedClass K M I L w m G (x + ∑ i ∈ N, (t i - a i) • y i) := by
  obtain ⟨b,e⟩ : ∃ b : M.obj ⟶ cokernel (canonicalPole H), poleRowClass M ((poleRow H).along b) = x :=
    presentation_surjects (M:=M) (poleRow H) ac x
  have r (i : σ) : ∃ v : M.obj ⟶ cokernel (canonicalPole H),
      poleRowClass M ((poleRow H).along v) = y i :=
    presentation_surjects (M:=M) (poleRow H) ac (y i)
  choose v hv using r
  have g := (bounded_iff K I L w m G ((poleRow H).along b)).mp (by rwa [e])
  filter_upwards [via_pole (M:=M) I a L w m H b v k N] with t l
  exact ⟨_,(translated_value (M:=M) (poleRow H) b v a N t).trans
    (congrArg₂ (· + ·) e (Finset.sum_congr rfl fun i _ =>
      congrArg (fun z : Cohomology M.dual.obj 1 => (t i - a i) • z) (hv i))),q l g⟩
end

section
/-! Weighted rank bounds are open on every affine parameter space of extension classes -/
theorem boundedClass.isOpen [Fintype σ]
    (H : J.IsEffectiveCartier)
    (ac : Subsingleton (Cohomology ((poleRow H).E ⊗ M.dual.obj) 1))
    (k : Monotone w) {G : ℕ → Prop} (q : Antitone G)
    (x : Cohomology M.dual.obj 1)
    (E : (σ → K) →ₗ[K] Cohomology M.dual.obj 1) :
    IsOpen {t : σ → K | boundedClass K M I L w m G (x + E t)} := by
  classical
  apply AffineParameters.isOpen_iff.mpr
  intro a ha
  have e : boundedClass K M I L w m G (x + E a) := ha
  filter_upwards [boundedClass.near I a L w m H ac k q Finset.univ e
    (fun i => E (Pi.single i 1))] with t r
  have b : ∑ i, (t i - a i) • Pi.single i (1 : K) = t - a := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  have h : E (t-a) = ∑ i, (t i - a i) • E (Pi.single i 1) := by
    rw [← b,map_sum]
    exact Finset.sum_congr rfl fun i _ => E.map_smul _ _
  rw [← h,map_sub,add_assoc,add_comm (E a),sub_add_cancel] at r
  exact r

variable [IsIntegral X] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
theorem boundedClass.degreeNine [Fintype σ]
    (p : Spec (.of K) ⟶ X) (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9)
    (k : Monotone w) {G : ℕ → Prop} (q : Antitone G)
    (E : (σ → K) →ₗ[K] Cohomology M.dual.obj 1) :
    IsOpen {t : σ → K | boundedClass K M I L w m G (E t)} := by
  obtain ⟨H,r⟩ := high_pole (M:=M) p hp g d
  simpa only [zero_add] using boundedClass.isOpen I L w m H r k q 0 E
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
