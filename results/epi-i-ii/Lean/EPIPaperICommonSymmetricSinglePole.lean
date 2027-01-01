import EPIPaperICommonSymmetricLeadingEvaluation

/-! Evaluation semicontinuity through the marked fibre and an arbitrary single pole in genus two -/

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
/-! The reduced image of a rational point is determined by its support -/
omit [IsIntegral X] in
theorem reduced_image {Y : Scheme.{u}} [IsReduced Y] (f : Y ⟶ X) [QuasiCompact f] :
    vanishingIdeal f.ker.support = f.ker := by
  rw [vanishingIdeal_support]
  ext U : 2
  change (f.ker.ideal U).radical = f.ker.ideal U
  rw [f.ker_apply U]
  apply le_antisymm _ Ideal.le_radical
  rintro x ⟨n,h⟩
  rw [RingHom.mem_ker,map_pow] at h
  exact IsNilpotent.eq_zero ⟨n,h⟩

omit [IsIntegral X] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] in
theorem same_cut (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _) (P : RationalSection K I)
    (u : P.x (closedPoint K) ∉ p.ker.support.compl) : I = p.ker := by
  let _ := p.isClosedImmersion_of_comp_eq_id hp
  let _ := P.x.isClosedImmersion_of_comp_eq_id P.base
  have s (q : Spec (.of K) ⟶ X) [IsClosedImmersion q] :
      (q.ker.support : Set X) = {q (closedPoint K)} := by
    rw [q.support_ker,q.isClosedEmbedding.isClosed_range.closure_eq]
    exact Set.Subset.antisymm (by rintro _ ⟨z,rfl⟩; exact congrArg q (Subsingleton.elim z _))
      (Set.singleton_subset_iff.mpr (Set.mem_range_self _))
  have v : P.x (closedPoint K) ∈ (p.ker.support : Set X) := not_not.mp u
  rw [s] at v
  have e : P.x.ker.support = p.ker.support := by
    apply SetLike.coe_injective
    rw [s,s,show P.x (closedPoint K) = p (closedPoint K) from v]
  rw [P.cut,← reduced_image P.x,e,reduced_image]
end

section
/-! Off the mark the normalized matrix gives the usual evaluation kernel -/
omit [IsIntegral X] [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] in
theorem normalized_off_mark (H : InvertibleSheaf X)
    (b : SaturatedChart (D:=B) R.i R.p H.obj) (t : Γ(X,b.domain))
    (Q : RationalSection K J) (u : (J.support : Set X) ⊆ b.domain)
    (n : Q.residue u t ≠ 0) (w : ℕ → ℕ) (m : ℕ) :
    let S := actualSaturatedWeightedSections (K:=K) R.i R.p I w m H.obj
    ∀ g : Fin (m+1) → S →ₗ[K] Γ(X,b.domain),
    (∀ i (s : S), coords b.affine b.pair b.twist s.val i = t ^ w i.val * g i s) →
    pointKernel K J S = LinearMap.ker (specialize g (Q.residue u)) := by
  intro S g e
  ext s
  rw [pointKernel_coordinates K J Q (twist_vector_bundle (B:=B) (N:=N) R.short H m)
    S b.affine u (localForm b.affine b.pair b.twist m).symm,
    LinearMap.mem_ker,funext_iff]
  apply forall_congr'
  intro i
  change Q.residue u (coords b.affine b.pair b.twist s.val i) = 0 ↔ Q.residue u (g i s) = 0
  rw [e,map_mul,map_pow,mul_eq_zero,or_iff_right (pow_ne_zero _ n)]
end

section
/-! Specialization to the marked fibre bounds ordinary evaluations generically -/
omit [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] in
theorem Presented.generic_from_mark (P : RationalSection K I) (H : InvertibleSheaf X)
    (b : SaturatedChart (D:=B) R.i R.p H.obj) (c : I.IsEffectiveCartier)
    (x : P.x (closedPoint K) ∈ b.domain) (e : LineFrame I.sheaf b.domain)
    (l : Monotone w) (m : ℕ) :
    let S := actualSaturatedWeightedSections (K:=K) R.i R.p I w m H.obj
    onCurveOpen K fun r => finrank K (pointKernel K r.ker S) ≤ count K R I w m (H.obj ⊗ I.sheaf) := by
  intro S
  let _ : Module.Finite K S := finite_all_weighted (B:=B) (N:=N) K I R.short H w m
  let t : Γ(X,b.domain) := I.sheafι.app b.domain e.section₀
  have a : I.ideal ⟨b.domain,b.affine⟩ = Ideal.span {t} := principal_frame I b.affine e
  obtain ⟨g,h⟩ := divided_coordinates (B:=B) (N:=N) K I R H b c t a w m
  let d := P.contains x
  obtain ⟨f,n,z⟩ := specialized_upper g (P.residue d)
  have u := (residue_basic K P d f).mpr n
  have v : X.basicOpen f ≠ ⊥ := fun k => (show P.x (closedPoint K) ∈ (⊥ : X.Opens) from k ▸ u)
  have y : X.basicOpen t ≠ ⊥ := by
    have : Nonempty b.domain := ⟨⟨_,x⟩⟩
    intro k
    have kt := (AlgebraicGeometry.basicOpen_eq_bot_iff t).mp k
    apply one_ne_zero (α:=Γ(X,b.domain))
    apply c.isSMulRegular_of_ideal_eq_span_singleton a
    simp only [kt,zero_smul]
  refine ⟨X.basicOpen f ⊓ X.basicOpen t,⟨generic_mem v,generic_mem y⟩,?_⟩
  intro r hr i
  let Q : RationalSection K r.ker := ⟨r,hr,rfl⟩
  let k := Q.contains (show r (closedPoint K) ∈ b.domain from X.basicOpen_le f i.1)
  have y₀ := (residue_basic K Q k t).mp i.2
  rw [normalized_off_mark (B:=B) (N:=N) K I R H b t Q k y₀ w m g h,
    ← normalized_at_mark (B:=B) (N:=N) K I R P H b c d t a l m g h]
  exact z (Q.residue k) ((residue_basic K Q k f).mp i.1)
end

section
/-! A single negative twist gives the generic bound even at the marked point -/
theorem Presented.twist_any (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (P : RationalSection K I) (H : InvertibleSheaf X) (l : Monotone w) (m : ℕ) :
    onCurveOpen K fun r => count K R I w m (H.obj ⊗ r.ker.sheaf) ≤
      count K R I w m (H.obj ⊗ p.ker.sheaf) := by
  by_cases u : P.x (closedPoint K) ∈ p.ker.support.compl
  · exact twist_generic (B:=B) (N:=N) K I R p hp P u H l m
  have a := same_cut K I p hp P u
  let c := rational_cartier P
  obtain ⟨O,x,⟨d⟩⟩ := line_around c.toInvertibleSheaf (P.x (closedPoint K))
  obtain ⟨_,⟨b,rfl⟩,i,k⟩ := Opens.isBasis_iff_nbhd.mp
    (saturated_cover (D:=B) (M:=N) R.short H) x
  let e : LineFrame I.sheaf b.domain :=
    (d.via (eqToIso c.toInvertibleSheaf_obj)).restrict (homOfLE k)
  have h := generic_from_mark (B:=B) (N:=N) K I R P H b c i e l m
  apply (h.and (point_off K (P.x (closedPoint K)))).transfer
  intro r _ t
  rw [← a]
  unfold count
  rw [weighted_point (B:=B) (N:=N) K I P t.2 R.short H l]
  exact t.1
end

section
/-! Semicontinuity for one moving positive point on a genus two curve -/
theorem Presented.one_actual_pole [IsAlgClosed K] (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (c : p.ker.IsEffectiveCartier) (P : RationalSection K I)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (H : InvertibleSheaf X)
    (l : Monotone w) (m : ℕ) :
    onCurveOpen K fun q => ∀ d : q.ker.IsEffectiveCartier,
      count K R I w m (withPole d ⊗ H).obj ≤ count K R I w m (withPole c ⊗ H).obj := by
  let _ := TauCeti.geometricallyConnected_of_section hp
  obtain ⟨r,d,hr,v,_⟩ := canonical_residual K p hp g c
  have h := twist_any (B:=B) (N:=N) K I R r hr P
    (InvertibleSheaf.relativeDifferentials K X ⊗ H) l m
  apply onCurveOpen.residual_pole K g h
  intro q s b e _ _ a t _
  rw [residual_count (B:=B) (N:=N) K I R q s b e a,
    residual_count (B:=B) (N:=N) K I R p r c d v]
  exact t

theorem Presented.poleBound.one [IsAlgClosed K] (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (c : p.ker.IsEffectiveCartier) (P : RationalSection K I)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (H : InvertibleSheaf X)
    (l : Monotone w) (m b : ℕ)
    (t : poleBound K M I w m (withPole c ⊗ H) b) :
    onCurveOpen K fun q => ∀ d : q.ker.IsEffectiveCartier,
      poleBound K M I w m (withPole d ⊗ H) b := by
  obtain ⟨r,k,B,N,R,e,v⟩ := t
  let _ := line_row_qc B N R
  have h := one_actual_pole (B:=B) (N:=N) K I R p hp c P g H l (m-1)
  apply h.transfer
  intro q _ y d
  exact ⟨r,k,B,N,R,e,(y d).trans v⟩
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
