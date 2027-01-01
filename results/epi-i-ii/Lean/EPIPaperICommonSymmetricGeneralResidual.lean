import EPIPaperICommonSymmetricOpenKernel

/-! Generic poles from a single auxiliary extension tested away from the marked point -/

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
open AffineParameters
variable {A : X.Modules} (D : EPI.ExtRow A T) (b : V ⟶ T)
open Lift (first)
variable {L : X.Modules} {K : Type u} [Field K] [X.Over (Spec (.of K))]
open Hartogs Filter
attribute [local instance] openAlgebra globalSectionsBaseModule
attribute [local instance 2100] Field.toCommRing
variable {σ : Type} (v : σ → (V ⟶ T)) (a : σ → K)
open TauCeti.AlgebraicGeometry
open EPI.NativeProjectedClosedJet EPI.NativeClosedBundleSectionKernel
variable (I : X.IdealSheafData)
open Module
attribute [local instance] Presented.split_qc Presented.pull_qc
open TauCeti.AlgebraicGeometry.Scheme.Modules
attribute [local instance] cohomologyBaseModule
open EPI.ActualNormalConnecting Branch
variable (K)
variable {B N M : InvertibleSheaf X}
open LineExtension Scheme.IdealSheafData IsLocalRing EPI.NativeMatchedPoleFirstOrder
open EPI.Incidence.Coble.CurveEuler
variable {J : X.IdealSheafData}
open EPI.NativeCurveFinitePointAvoidance
variable (R : EPI.ExtRow B.obj N.obj)
variable {C : InvertibleSheaf X}
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  (p : Spec (.of K) ⟶ X)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_tensorProduct mk_eq_mk_iff)
variable {H : InvertibleSheaf X}
variable [R.E.IsQuasicoherent] {w : ℕ → ℕ}

section
/-! Upper bound for the evaluation kernel on the chosen weighted subspace -/
omit [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] in
theorem Presented.generic_fibre (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (H : InvertibleSheaf X) (w : ℕ → ℕ) (m : ℕ) :
    let S := actualSaturatedWeightedSections (K:=K) R.i R.p I w m H.obj
    onCurveOpen K fun r => finrank K (pointKernel K r.ker S) ≤ finrank K (pointKernel K p.ker S) := by
  intro S
  let _ : Module.Finite K S := finite_all_weighted (B:=B) (N:=N) K I R.short H w m
  obtain ⟨_,⟨C,rfl⟩,u,_⟩ := Opens.isBasis_iff_nbhd.mp (saturated_cover (D:=B) (M:=N) R.short H)
    (show p (closedPoint K) ∈ (⊤ : X.Opens) from trivial)
  exact pointKernel_generic K (twist_vector_bundle (B:=B) (N:=N) R.short H m)
    S C.affine (localForm C.affine C.pair C.twist m).symm p hp u
end

section
/-! A general rational point has Cartier support disjoint from a fixed image -/
theorem point_off (x : X) :
    onCurveOpen K fun r : Spec (.of K) ⟶ X => x ∈ r.ker.support.compl := by
  apply onCurveOpen.of_finite
  filter_upwards [eventually_cofinite_ne x] with y hy
  intro r hr e
  let _ := r.isClosedImmersion_of_comp_eq_id hr
  change x ∉ (r.ker.support : Set X)
  rw [r.support_ker,r.isClosedEmbedding.isClosed_range.closure_eq]
  rintro ⟨z,h⟩
  apply hy
  exact e.symm.trans ((congrArg r (Subsingleton.elim (closedPoint K) z)).trans h)

theorem Presented.twist_generic (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (P : RationalSection K I) (u : P.x (closedPoint K) ∈ p.ker.support.compl)
    (H : InvertibleSheaf X) (l : Monotone w) (m : ℕ) :
    onCurveOpen K fun r => count K R I w m (H.obj ⊗ r.ker.sheaf) ≤
      count K R I w m (H.obj ⊗ p.ker.sheaf) := by
  have h := generic_fibre (B:=B) (N:=N) K I R p hp H w m
  apply (h.and (point_off K (P.x (closedPoint K)))).transfer
  intro r _ t
  dsimp only [count]
  rw [weighted_point (B:=B) (N:=N) K I P t.2 R.short H l,
    weighted_point (B:=B) (N:=N) K I P u R.short H l]
  exact t.1
end

section
/-! A pole paired by the canonical pencil is an ordinary negative twist in a fixed symmetric series -/
omit [IsIntegral X] [IsProper (X ↘ Spec (.of K))] in
theorem Presented.residual_count (q r : Spec (.of K) ⟶ X)
    (c : q.ker.IsEffectiveCartier) (d : r.ker.IsEffectiveCartier)
    (v : mk (withPole c) = mk (InvertibleSheaf.relativeDifferentials K X) * mk d.toInvertibleSheaf)
    (H : InvertibleSheaf X) (w : ℕ → ℕ) (m : ℕ) :
    count K R I w m ((withPole c) ⊗ H).obj =
      count K R I w m (((InvertibleSheaf.relativeDifferentials K X) ⊗ H).obj ⊗ r.ker.sheaf) := by
  let G := InvertibleSheaf.relativeDifferentials K X
  let L := G ⊗ H
  have t (A : InvertibleSheaf X) : mk (A ⊗ H) = mk A * mk H :=
    (mk_eq_mk_iff.mpr ⟨(A.tensorProductObjIso H).symm⟩).trans (mk_tensorProduct A H)
  have e : mk (withPole c ⊗ H) = mk (L.tensorProduct d.toInvertibleSheaf) := by
    rw [t,mk_tensorProduct,show mk L = mk G * mk H from t G,v,mul_right_comm]
  obtain ⟨a⟩ := mk_eq_mk_iff.mp e
  let t : ((withPole c) ⊗ H).obj ≅ L.obj ⊗ r.ker.sheaf := a ≪≫ L.tensorProductObjIso d.toInvertibleSheaf
  exact weighted_iso (K:=K) (I:=I) (B:=B) (N:=N) (j:=R.i) (q:=R.p) t w m
end

section
/-! One auxiliary bundle at one residual point gives the rank bound for every general pole -/
theorem Presented.poles_from_residual [IsAlgClosed K]
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (P : RationalSection K I) (u : P.x (closedPoint K) ∈ p.ker.support.compl)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (H : InvertibleSheaf X)
    (l : Monotone w) (m : ℕ) :
    onCurveOpen K fun q => ∀ c : q.ker.IsEffectiveCartier,
      count K R I w m (withPole c ⊗ H).obj ≤
        count K R I w m (((InvertibleSheaf.relativeDifferentials K X) ⊗ H).obj ⊗ p.ker.sheaf) := by
  let _ := TauCeti.geometricallyConnected_of_section hp
  have h := twist_generic (B:=B) (N:=N) K I R p hp P u
    (InvertibleSheaf.relativeDifferentials K X ⊗ H) l m
  apply onCurveOpen.residual_pole K g h
  intro q r c d _ _ a t _
  rw [residual_count (B:=B) (N:=N) K I R q r c d a]
  exact t
end

section
/-! For the second pure rank test one residual point and one extension suffice -/
theorem Presented.poleBound.from_residual [IsAlgClosed K]
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (P : RationalSection K I) (u : P.x (closedPoint K) ∈ p.ker.support.compl)
    (d : p.ker.IsEffectiveCartier) (g : HasGenus (X ↘ Spec (.of K)) 2) (l : Monotone w)
    (H : InvertibleSheaf X) (m b : ℕ)
    (t : poleBound K M I w m (lineOnTwist (InvertibleSheaf.relativeDifferentials K X ⊗ H) d) b) :
    onCurveOpen K fun q => ∀ c : q.ker.IsEffectiveCartier,
      poleBound K M I w m (withPole c ⊗ H) b := by
  obtain ⟨r,k,B,N,R,e,v⟩ := t
  let _ := line_row_qc B N R
  have h := poles_from_residual (B:=B) (N:=N) K I R p hp P u g H l (m-1)
  apply h.transfer
  intro q _ y c
  exact ⟨r,k,B,N,R,e,(y c).trans v⟩
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
