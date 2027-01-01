import EPIPaperICommonSymmetricGeneralResidual
import EPIPaperICommonLiftCartierFrame

/-! Normalized leading coefficients of a weighted linear series at its own mark -/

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
variable {H : InvertibleSheaf X}
variable {j : B.obj ⟶ V} {q : V ⟶ N.obj} {z : j ≫ q = 0}
variable [V.IsQuasicoherent]
variable {w : ℕ → ℕ} [R.E.IsQuasicoherent]

section
/-! Exact division of a linear family by a regular scalar -/
theorem divided_linear {E F : Type*} [AddCommGroup E] [Module K E] [CommRing F]
    [Algebra K F] (f : E →ₗ[K] F) (t : F) (h : IsSMulRegular F t)
    (d : ∀ x, t ∣ f x) : ∃ g : E →ₗ[K] F, ∀ x, f x = t * g x := by
  choose g e using d
  have a (x y : E) : g (x+y) = g x + g y := by
    apply h
    change t * _ = t * _
    rw [← e,mul_add,← e,← e,map_add]
  have b (r : K) (x : E) : g (r • x) = r • g x := by
    apply h
    change t * _ = t * _
    rw [← e,mul_smul_comm,← e,_root_.map_smul]
  exact ⟨⟨⟨g,a⟩,b⟩,e⟩
end

section
/-! The coefficient of an ideal frame generates the entire affine ideal -/
theorem principal_frame (h : IsAffineOpen U) (e : LineFrame I.sheaf U) :
    I.ideal ⟨U,h⟩ = Ideal.span {(show Γ(X,U) from I.sheafι.app U e.section₀)} := by
  rw [← I.sections_eq_ideal]
  apply le_antisymm
  · intro u hu
    obtain ⟨a,h₁⟩ := e.at_self.surjective (I.sectionMk u hu)
    rw [Ideal.mem_span_singleton]
    refine ⟨a,?_⟩
    rw [mul_comm]
    exact ((I.sheafι.app_smul _ _).symm.trans
      ((congrArg (I.sheafι.app U) h₁).trans (I.sheafι_app_sectionMk u hu))).symm
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (I.sheafι_app_mem U e.section₀))

theorem coordinates_times (f : T ⟶ W) (h : IsAffineOpen U) (b : Pair V U)
    (l : LineFrame W U) (v : LineFrame T U) (t : Γ(X,U))
    (p : f.app U v.section₀ = t • l.section₀) (s : Γ(symPow V m ⊗ T,⊤)) :
    coords h b l ((symPow V m ◁ f).app ⊤ s) = t • coords h b v s := by
  apply (LinearEquiv.symm_apply_eq (localForm h b l m)).mpr
  rw [← Hom.naturality_apply,← reconstruct h b v s,_root_.map_smul]
  change (symPow V m ◁ f).app U (frame V h _ m _) = t • frame V h l m _
  rw [frame_eq,whiskerLeft_app_tmulRight,frame_eq,p,tmulRight_smul]
  rfl
end

section
/-! Divide the coordinates of a saturated series by their prescribed powers -/
theorem divided_coordinates (H : InvertibleSheaf X)
    (b : SaturatedChart (D:=B) R.i R.p H.obj) (c : I.IsEffectiveCartier)
    (t : Γ(X,b.domain)) (a : I.ideal ⟨b.domain,b.affine⟩ = Ideal.span {t})
    (w : ℕ → ℕ) (m : ℕ) :
    let S := actualSaturatedWeightedSections (K:=K) R.i R.p I w m H.obj
    ∃ g : Fin (m+1) → S →ₗ[K] Γ(X,b.domain), ∀ i (s : S),
      coords b.affine b.pair b.twist s.val i = t ^ w i.val * g i s := by
  intro S
  let f := sectionCoordinate K S (localForm b.affine b.pair b.twist m).symm
  have d (i : Fin (m+1)) (s : S) : t ^ w i.val ∣ f i s := by
    have h : coords b.affine b.pair b.twist s.val i ∈
        I.ideal ⟨b.domain,b.affine⟩ ^ w i.val :=
      s.property b.domain b.affine b.line b.pair b.good b.twist i
    rw [a,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h
    exact h
  choose g e using fun i => divided_linear K (f i) _ ((c.isSMulRegular_of_ideal_eq_span_singleton a).pow _) (d i)
  exact ⟨g,e⟩
end

section
/-! Twisting through the mark raises every entry of the filtration by one -/
theorem raise_flag {F : Type*} [CommRing F] (t : F) (d : IsSMulRegular F t)
    (w : ℕ → ℕ) (v : Fin (m+1) → F) :
    t • v ∈ flag (Ideal.span {t}) (fun i => w i + 1) m ↔
      v ∈ flag (Ideal.span {t}) w m := by
  change (∀ i : Fin (m+1), t * v i ∈ (Ideal.span {t}) ^ (w i.val + 1)) ↔
    (∀ i : Fin (m+1), v i ∈ (Ideal.span {t}) ^ w i.val)
  simp only [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  simp only [pow_succ']
  apply forall_congr'
  intro i
  constructor
  · rintro ⟨a,h⟩
    rw [mul_assoc] at h
    exact ⟨a,d h⟩
  · rintro ⟨a,h⟩
    exact ⟨a,by rw [h,mul_assoc]⟩

theorem twist_at_mark (H : InvertibleSheaf X)
    (b : SaturatedChart (D:=B) R.i R.p H.obj) (c : I.IsEffectiveCartier)
    (p : (I.support : Set X) ⊆ b.domain) (t : Γ(X,b.domain))
    (a : I.ideal ⟨b.domain,b.affine⟩ = Ideal.span {t}) (l : Monotone w)
    (s : Γ(symPow R.E m ⊗ (H.obj ⊗ I.sheaf),⊤)) :
    (symPow R.E m ◁ includeIdeal H.obj I).app ⊤ s ∈
        weighted R.i R.p I (fun i => w i + 1) m H.obj ↔
      s ∈ weighted R.i R.p I w m (H.obj ⊗ I.sheaf) := by
  obtain ⟨v,hv⟩ := Lift.twisted_frame c b.affine t a b.twist
  have k : Monotone (fun i => w i + 1) := fun _ _ e => Nat.add_le_add_right (l e) _
  rw [mem_weighted,mem_weighted,
    one_chart R.short b.affine b.good b.twist I p k,
    one_chart R.short b.affine b.good v I p l,
    coordinates_times _ b.affine b.pair _ v t hv,a]
  exact raise_flag _ (c.isSMulRegular_of_ideal_eq_span_singleton a) _ _
end

section
/-! The extra vanishing condition on the whole weighted series is exactly a twist -/
theorem Presented.mark_shift (P : RationalSection K I) (H : InvertibleSheaf X)
    (b : SaturatedChart (D:=B) R.i R.p H.obj) (c : I.IsEffectiveCartier)
    (p : (I.support : Set X) ⊆ b.domain) (t : Γ(X,b.domain))
    (a : I.ideal ⟨b.domain,b.affine⟩ = Ideal.span {t}) (l : Monotone w) (m : ℕ) :
    count K R I w m (H.obj ⊗ I.sheaf) = count K R I (fun i => w i + 1) m H.obj := by
  let S := actualSaturatedWeightedSections (K:=K) R.i R.p I (fun i => w i + 1) m H.obj
  have y : pointKernel K I S = ⊤ := by
    apply top_unique
    intro s _
    rw [pointKernel_coordinates K I P (twist_vector_bundle (B:=B) (N:=N) R.short H m)
      S b.affine p (localForm b.affine b.pair b.twist m).symm]
    intro i
    have h : coords b.affine b.pair b.twist s.val i ∈ I.ideal ⟨b.domain,b.affine⟩ :=
      Ideal.pow_le_self (Nat.succ_ne_zero (w i.val))
        (s.property b.domain b.affine b.line b.pair b.good b.twist i)
    rw [P.kernel p b.affine] at h
    exact h
  change finrank K _ = finrank K S
  rw [← finrank_top K S,← y]
  apply pointKernel_dimension K I (twist_vector_bundle (B:=B) (N:=N) R.short H m)
    _ _ (α_ (symPow R.E m) H.obj I.sheaf).symm (symPow R.E m ◁ includeIdeal H.obj I)
  · rw [includeIdeal,includeIdeal,rightUnitor_tensor_hom,Iso.symm_hom,whiskerLeft_comp]
    erw [associator_naturality_right_assoc (symPow R.E m) H.obj
      (show I.sheaf ⟶ 𝟙_ X.Modules from I.sheafι),Iso.inv_hom_id_assoc]
  · exact twist_at_mark (B:=B) (N:=N) I R H b c p t a l
end

section
/-! The leading coefficient test records one more order of vanishing -/
theorem leading_term {F : Type*} [CommRing F] [Algebra K F] (t : F) (d : IsSMulRegular F t)
    (u : F →ₐ[K] K) (a : Ideal.span {t} = RingHom.ker u.toRingHom)
    (x : F) (n : ℕ) : u x = 0 ↔ t ^ n * x ∈ Ideal.span {t} ^ (n+1) := by
  change u.toRingHom x = 0 ↔ _
  rw [← RingHom.mem_ker,← a,Ideal.span_singleton_pow,Ideal.mem_span_singleton,
    Ideal.mem_span_singleton,pow_succ]
  constructor
  · rintro ⟨v,h⟩
    exact ⟨v,by rw [h,mul_assoc]⟩
  · rintro ⟨v,h⟩
    rw [mul_assoc] at h
    exact ⟨v,(d.pow n) h⟩

theorem raise_flag_le (H : InvertibleSheaf X) (w : ℕ → ℕ) (m : ℕ) :
    actualSaturatedWeightedSections (K:=K) R.i R.p I (fun i => w i + 1) m H.obj ≤
      actualSaturatedWeightedSections (K:=K) R.i R.p I w m H.obj := by
  intro x hx O h e b y v i
  exact Ideal.pow_le_pow_right (Nat.le_succ (w i.val)) (hx O h e b y v i)
end

section
/-! Exact dimension of the normalized evaluation kernel at the marked point -/
theorem Presented.normalized_at_mark (P : RationalSection K I) (H : InvertibleSheaf X)
    (b : SaturatedChart (D:=B) R.i R.p H.obj) (c : I.IsEffectiveCartier)
    (p : (I.support : Set X) ⊆ b.domain) (t : Γ(X,b.domain))
    (a : I.ideal ⟨b.domain,b.affine⟩ = Ideal.span {t}) (l : Monotone w) (m : ℕ) :
    let S := actualSaturatedWeightedSections (K:=K) R.i R.p I w m H.obj
    ∀ g : Fin (m+1) → S →ₗ[K] Γ(X,b.domain),
    (∀ i (s : S), coords b.affine b.pair b.twist s.val i = t ^ w i.val * g i s) →
    finrank K (LinearMap.ker (specialize g (P.residue p))) = count K R I w m (H.obj ⊗ I.sheaf) := by
  intro S g e
  let D := LinearMap.ker (specialize g (P.residue p))
  let E := actualSaturatedWeightedSections (K:=K) R.i R.p I (fun i => w i + 1) m H.obj
  have k : Monotone (fun i => w i + 1) := fun _ _ h => Nat.add_le_add_right (l h) _
  have r : Ideal.span {t} = RingHom.ker (P.residue p).toRingHom := a.symm.trans (P.kernel p b.affine)
  have y (s : S) : s ∈ D ↔ s.val ∈ E := by
    change specialize g (P.residue p) s = 0 ↔ Allowed R.i R.p I (fun i => w i + 1) s.val
    rw [funext_iff,one_chart R.short b.affine b.good b.twist I p k,a]
    apply forall_congr'
    intro i
    change P.residue p (g i s) = 0 ↔ coords b.affine b.pair b.twist s.val i ∈
      Ideal.span {t} ^ (w i.val + 1)
    rw [e]
    exact leading_term K t (c.isSMulRegular_of_ideal_eq_span_singleton a) _ r _ _
  have d : D.map S.subtype = E := by
    ext x
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact (y s).mp hs
    · intro hx
      let s : S := ⟨x,raise_flag_le (B:=B) (N:=N) K I R H w m hx⟩
      exact ⟨s,(y s).mpr hx,rfl⟩
  rw [mark_shift (B:=B) (N:=N) K I R P H b c p t a l]
  change finrank K D = finrank K E
  rw [← d]
  exact (Submodule.equivMapOfInjective S.subtype S.subtype_injective D).finrank_eq
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
