import EPIPaperICommonSymmetricResidualPencil
import EPIPaperICommonLiftOffSupport

/-! Weighted sections of a disjoint negative twist on any line extension identify with the evaluation kernel -/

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

section
/-! Multiplying by the ideal of a disjoint point preserves and reflects the weighted test -/
theorem coordinates_outside (f : T ⟶ W) (h : IsAffineOpen U) (b : Pair V U)
    (l : LineFrame W U) (v : LineFrame T U) (p : f.app U v.section₀ = l.section₀)
    (s : Γ(symPow V m ⊗ T,⊤)) :
    coords h b l ((symPow V m ◁ f).app ⊤ s) = coords h b v s := by
  apply (LinearEquiv.symm_apply_eq (localForm h b l m)).mpr
  rw [← Hom.naturality_apply,← reconstruct h b v s]
  change (symPow V m ◁ f).app U (frame V h _ m _) = frame V h l m _
  rw [frame_eq,whiskerLeft_app_tmulRight,frame_eq,p]
  rfl

theorem allowed_off_mark [IsSeparated (X ↘ Spec (.of K))] (P : RationalSection K I)
    (u : P.x (closedPoint K) ∈ J.support.compl) (a : (ShortComplex.mk j q z).ShortExact)
    (H : InvertibleSheaf X) {w : ℕ → ℕ} (l : Monotone w)
    (s : Γ(symPow V m ⊗ (H.obj ⊗ J.sheaf),⊤)) :
    (symPow V m ◁ includeIdeal H.obj J).app ⊤ s ∈ weighted j q I w m H.obj ↔
      s ∈ weighted j q I w m (H.obj ⊗ J.sheaf) := by
  obtain ⟨_,⟨C,rfl⟩,hx,h⟩ := Opens.isBasis_iff_nbhd.mp
    (saturated_cover (D:=B) (M:=N) a H) u
  obtain ⟨b,hb⟩ := Lift.off_support h C.twist
  rw [mem_weighted,mem_weighted,one_chart a C.affine C.good C.twist I (P.contains hx) l,
    one_chart a C.affine C.good b I (P.contains hx) l,coordinates_outside _ C.affine C.pair _ b hb]
end

section
/-! The twisted symmetric sheaf of any line extension is a vector bundle -/
theorem twist_vector_bundle (a : (ShortComplex.mk j q z).ShortExact)
    (H : InvertibleSheaf X) (m : ℕ) :
    Scheme.Modules.isFiniteLocallyFree X (symPow V m ⊗ H.obj) := by
  let A := SaturatedChart.domain (j:=j) (q:=q) (T:=H.obj)
  have b : ⨆ i, A i = ⊤ := by
    apply top_unique
    intro x hx
    obtain ⟨_,⟨i,rfl⟩,u,_⟩ := Opens.isBasis_iff_nbhd.mp
      (saturated_cover (D:=B) (M:=N) a H) hx
    exact Opens.mem_iSup.mpr ⟨i,u⟩
  apply (symPow V m ⊗ H.obj).isFiniteLocallyFree_of_finite_projective_sections
    A (fun i => i.affine) b
  intro i
  let e := localForm i.affine i.pair i.twist m
  exact ⟨Module.Finite.equiv e,Module.Projective.of_equiv e⟩

theorem finite_bundle_sections [IsProper (X ↘ Spec (.of K))]
    (a : Scheme.Modules.isFiniteLocallyFree X T) : Module.Finite K Γ(T,⊤) := by
  let _ : T.IsFinitePresentation := a.2
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  let _ := Scheme.Modules.finite_cohomology_of_isProper K T 0
  exact Module.Finite.equiv (cohomologyZeroBaseLinearEquiv K X T)

theorem finite_all_weighted [IsProper (X ↘ Spec (.of K))]
    (a : (ShortComplex.mk j q z).ShortExact) (H : InvertibleSheaf X)
    (w : ℕ → ℕ) (m : ℕ) :
    Module.Finite K (actualSaturatedWeightedSections (K:=K) j q I w m H.obj) := by
  let _ := finite_bundle_sections K (twist_vector_bundle (B:=B) (N:=N) a H m)
  infer_instance
end

section
/-! Imposing an additional point on any global linear series of a vector bundle -/
def pointKernel (J : X.IdealSheafData) (S : Submodule K Γ(T,⊤)) : Submodule K S :=
  (LinearMap.range (linear K (includeIdeal T J))).comap S.subtype

theorem pointKernel_iff (J : X.IdealSheafData) (a : Scheme.Modules.isFiniteLocallyFree X T)
    (S : Submodule K Γ(T,⊤)) (s : S) :
    s ∈ pointKernel K J S ↔ J.subschemeι.pullbackSectionsLE T ⊤ ⊤
      J.subschemeι.preimage_top.ge s.val = 0 := by
  let F : FiniteLocallyFreeSheaf X := ⟨T,a⟩
  rw [actual_native_closed_bundle_section_kernel J F s.val]
  exact ⟨fun ⟨t,h⟩ => ⟨t,h,fun _ e => idealApp_injective J F (e.trans h.symm)⟩,
    fun ⟨t,h,_⟩ => ⟨t,h⟩⟩

theorem pointKernel_dimension (J : X.IdealSheafData) (a : Scheme.Modules.isFiniteLocallyFree X T)
    (S : Submodule K Γ(T,⊤)) (P : Submodule K Γ(W,⊤))
    (e : W ≅ T ⊗ J.sheaf) (f : W ⟶ T) (r : e.hom ≫ includeIdeal T J = f)
    (b : ∀ s, f.app ⊤ s ∈ S ↔ s ∈ P) :
    finrank K P = finrank K (pointKernel K J S) := by
  let F : FiniteLocallyFreeSheaf X := ⟨T,a⟩
  let n := ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)
  subst f
  let l := linear K (e.hom ≫ includeIdeal T J)
  have u (s : P) : l s.val ∈ S := (b _).mpr s.property
  have v (s : P) : (⟨l s.val,u s⟩ : S) ∈ pointKernel K J S := ⟨e.hom.app ⊤ s.val,rfl⟩
  let g := ((l.comp P.subtype).codRestrict S u).codRestrict (pointKernel K J S) v
  apply LinearEquiv.finrank_eq (LinearEquiv.ofBijective g _)
  constructor
  · intro x y h
    exact Subtype.ext (n.injective (idealApp_injective J F
      (congrArg (fun t : pointKernel K J S => t.val.val) h)))
  · intro y
    obtain ⟨t,k⟩ := y.property
    obtain ⟨x,rfl⟩ := n.surjective t
    have r : l x = y.val.val := k
    exact ⟨⟨x,(b _).mp (show l x ∈ S by rw [r];exact y.val.property)⟩,
      Subtype.ext (Subtype.ext r)⟩
end

section
/-! A weighted linear series twisted down at a disjoint point computes precisely the evaluation kernel -/
theorem weighted_point [IsSeparated (X ↘ Spec (.of K))] (P : RationalSection K I)
    (u : P.x (closedPoint K) ∈ J.support.compl) (a : (ShortComplex.mk j q z).ShortExact)
    (H : InvertibleSheaf X) {w : ℕ → ℕ} (l : Monotone w) (m : ℕ) :
    finrank K (actualSaturatedWeightedSections (K:=K) j q I w m (H.obj ⊗ J.sheaf)) =
      finrank K (pointKernel K J (actualSaturatedWeightedSections (K:=K) j q I w m H.obj)) := by
  apply pointKernel_dimension K J (twist_vector_bundle (B:=B) (N:=N) a H m)
    _ _ (α_ (symPow V m) H.obj J.sheaf).symm (symPow V m ◁ includeIdeal H.obj J)
  · rw [includeIdeal,includeIdeal,rightUnitor_tensor_hom,Iso.symm_hom,whiskerLeft_comp]
    erw [associator_naturality_right_assoc (symPow V m) H.obj
      (show J.sheaf ⟶ 𝟙_ X.Modules from J.sheafι),Iso.inv_hom_id_assoc]
  · exact allowed_off_mark (B:=B) (N:=N) (I:=I) (K:=K) P u a H l

theorem weighted_iso (e : T ≅ W) (w : ℕ → ℕ) (m : ℕ) :
    finrank K (actualSaturatedWeightedSections (K:=K) j q I w m T) =
      finrank K (actualSaturatedWeightedSections (K:=K) j q I w m W) := by
  let S := actualSaturatedWeightedSections (K:=K) j q I w m T
  let H := actualSaturatedWeightedSections (K:=K) j q I w m W
  let l := linear K (symPow V m ◁ e.hom)
  let t := (l.comp S.subtype).codRestrict H
    (fun s => weighted_twist (j:=j) (q:=q) (I:=I) (u₀:=w) e s.property)
  let g := (symPow V m ◁ᵢ e)
  let n := ConcreteCategory.bijective_of_isIso (g.hom.app ⊤)
  apply LinearEquiv.finrank_eq (LinearEquiv.ofBijective t _)
  constructor
  · intro x y h
    exact Subtype.ext (n.injective (congrArg Subtype.val h))
  · intro y
    refine ⟨⟨g.inv.app ⊤ y.val,
      weighted_twist (j:=j) (q:=q) (I:=I) (u₀:=w) e.symm y.property⟩,Subtype.ext ?_⟩
    change (g.inv ≫ g.hom).app ⊤ y.val = _
    rw [Iso.inv_hom_id]
    rfl
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
