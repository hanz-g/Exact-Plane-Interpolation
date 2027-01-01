import EPIPaperICommonSymmetricAnySubline
import EPIPaperIScalarDegreeOnePoint
import EPINativeCanonicalOrdinaryPole
import EPINativeTwoSectionPointKernel

/-! On a genus-two curve a dense open test at the canonical residual point suffices for general poles -/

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
open TauCeti.AlgebraicGeometry.LineBundleClass (mk)
variable [GeometricallyConnected (X ↘ Spec (.of K))]
open EPI.NativeTwoSectionPointKernel
variable [IsAlgClosed K]

section
/-! The unique canonical pencil direction at a rational point of a genus-two curve -/
theorem canonical_direction (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2) :
    let j := p.ker.subschemeι
    (∀ t : Γ((InvertibleSheaf.relativeDifferentials K X).obj,⊤),
      j.pullbackSectionsLE (InvertibleSheaf.relativeDifferentials K X).obj ⊤ ⊤ j.preimage_top.ge t = 0 ↔
        p (closedPoint K) ∉ (InvertibleSheaf.relativeDifferentials K X).obj.nonvanishingLocus t) ∧
      ∃ s : Γ((InvertibleSheaf.relativeDifferentials K X).obj,⊤), s ≠ 0 ∧
        ∀ t : Γ((InvertibleSheaf.relativeDifferentials K X).obj,⊤),
          p (closedPoint K) ∉ (InvertibleSheaf.relativeDifferentials K X).obj.nonvanishingLocus t ↔
            ∃ c : K, c • s = t := by
  obtain ⟨m,t⟩ := g
  let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 1) := m
  have i : X.genus K = 2 := by rw [Scheme.genus_def]; exact t
  have h : finrank K Γ((InvertibleSheaf.relativeDifferentials K X).obj,⊤) = 2 := by
    rw [← (cohomologyZeroBaseLinearEquiv K X (InvertibleSheaf.relativeDifferentials K X).obj).finrank_eq,
      InvertibleSheaf.relativeDifferentials_obj,
      finrank_cohomology_zero_relativeDifferentials_of_smooth,i]
  have a := actual_native_two_section_point_kernel K (InvertibleSheaf.relativeDifferentials K X)
    (InvertibleSheaf.isGloballyGenerated_relativeDifferentials_of_genus_pos (by rw [i]; decide)) h p hp
  rw [pow_one] at a
  obtain ⟨l,s,n,v⟩ := a
  exact ⟨l,s,n,fun z => (l z).symm.trans (v z)⟩
end

section
/-! Avoid any finite collection of rational points with the residual canonical zero -/
theorem canonical_avoid (g : HasGenus (X ↘ Spec (.of K)) 2) (D : Finset X) :
    ∀ᶠ x : X in cofinite, ∀ s : Γ((InvertibleSheaf.relativeDifferentials K X).obj,⊤), s ≠ 0 →
      x ∉ (InvertibleSheaf.relativeDifferentials K X).obj.nonvanishingLocus s →
      ∀ r : Spec (.of K) ⟶ X, r ≫ (X ↘ Spec (.of K)) = 𝟙 _ →
        r (closedPoint K) ∈ D → r (closedPoint K) ∈ (InvertibleSheaf.relativeDifferentials K X).obj.nonvanishingLocus s := by
  classical
  have h (y : X) (_ : y ∈ D) :
      ∀ᶠ x : X in cofinite, ∀ s : Γ((InvertibleSheaf.relativeDifferentials K X).obj,⊤), s ≠ 0 →
        x ∉ (InvertibleSheaf.relativeDifferentials K X).obj.nonvanishingLocus s →
        ∀ r : Spec (.of K) ⟶ X, r ≫ (X ↘ Spec (.of K)) = 𝟙 _ →
          r (closedPoint K) = y → y ∈ (InvertibleSheaf.relativeDifferentials K X).obj.nonvanishingLocus s := by
    by_cases v : ∃ r : Spec (.of K) ⟶ X, r ≫ (X ↘ Spec (.of K)) = 𝟙 _ ∧ r (closedPoint K) = y
    · obtain ⟨r,hr,rfl⟩ := v
      obtain ⟨_,t,n,a⟩ := canonical_direction K r hr g
      have b : ∀ᶠ x : X in cofinite, x ∈ (InvertibleSheaf.relativeDifferentials K X).obj.nonvanishingLocus t :=
        (actual_native_line_nonzero_section_finite_zero_support K (InvertibleSheaf.relativeDifferentials K X) t n).1
      filter_upwards [b] with x hx
      intro s hs hy _ _ _
      by_contra i
      obtain ⟨c,rfl⟩ := (a s).mp i
      have nc : c ≠ 0 := fun k => hs (by rw [k,zero_smul])
      have f : x ∈ (InvertibleSheaf.relativeDifferentials K X).obj.nonvanishingLocus (c⁻¹ • c • t) := by
        rw [inv_smul_smul₀ nc]
        exact hx
      rw [Scheme.Modules.base_smul_globalSections K X (InvertibleSheaf.relativeDifferentials K X).obj c⁻¹,
        Scheme.Modules.nonvanishingLocus_smul] at f
      exact hy f.2
    · exact Eventually.of_forall fun _ _ _ _ r u t => (v ⟨r,u,t⟩).elim
  filter_upwards [(eventually_all_finset D).mpr h] with x hx
  exact fun s n u r hr w => hx _ w s n u r hr rfl
end

section
/-! The residual point in the canonical divisor through a given rational point -/
theorem canonical_residual (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (c : p.ker.IsEffectiveCartier) :
    ∃ (r : Spec (.of K) ⟶ X) (d : r.ker.IsEffectiveCartier), r ≫ (X ↘ Spec (.of K)) = 𝟙 _ ∧
      mk (withPole c) = mk (InvertibleSheaf.relativeDifferentials K X) * mk d.toInvertibleSheaf ∧
      ∃ s : Γ((InvertibleSheaf.relativeDifferentials K X).obj,⊤), s ≠ 0 ∧ p (closedPoint K) ∉ (InvertibleSheaf.relativeDifferentials K X).obj.nonvanishingLocus s ∧
        r (closedPoint K) ∉ (InvertibleSheaf.relativeDifferentials K X).obj.nonvanishingLocus s := by
  let _ : RelativeDimensionLE 1 (X ↘ Spec (.of K)) := relativeDimensionLE_of_smoothOfRelativeDimension 1 _
  let L := lineOnTwist (InvertibleSheaf.relativeDifferentials K X) c
  obtain ⟨l,s,n,a⟩ := canonical_direction K p hp g
  have y := (a s).mpr ⟨1,one_smul K _⟩
  obtain ⟨t,h,_⟩ := (actual_native_closed_bundle_section_kernel p.ker
    ((InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.relativeDifferentials K X)) s).mp ((l s).mpr y)
  have m : t ≠ 0 := by rintro rfl; exact n (h.symm.trans (map_zero _))
  have z : L.eulerDegree K = 1 := by
    obtain ⟨b,e⟩ := g
    let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 1) := b
    let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
      Scheme.Modules.finite_cohomology_of_isProper K _ _
    have i : X.genus K = 2 := by rw [Scheme.genus_def]; exact e
    have j := point_power_degree p hp 1
    rw [pow_one] at j
    obtain ⟨_,j⟩ := j
    rw [← InvertibleSheaf.eulerDegree_congr K
      (show ((InvertibleSheaf.relativeDifferentials K X).tensorProduct c.toInvertibleSheaf).obj ≅ L.obj from
        (InvertibleSheaf.relativeDifferentials K X).tensorProductObjIso c.toInvertibleSheaf),InvertibleSheaf.eulerDegree_tensorProduct,
      eulerDegree_relativeDifferentials_of_smooth,i]
    change c.toInvertibleSheaf.eulerDegree K = _ at j
    rw [j]
    norm_num
  obtain ⟨r,k⟩ := degree_one_point (E:=L) z m
  have f := L.isEffectiveCartier_zeroIdealSheaf m
  let d : r.x.ker.IsEffectiveCartier := r.cut ▸ f
  refine ⟨r.x,d,r.base,?_,s,n,y,?_⟩
  · have u : mk d.toInvertibleSheaf = (mk L)⁻¹ := by
      have v (D : X.IdealSheafData) (i : D = L.zeroIdealSheaf t) (j : D.IsEffectiveCartier) :
          mk j.toInvertibleSheaf = (mk L)⁻¹ := by
        subst D
        exact L.mk_toInvertibleSheaf_zeroIdealSheaf m
      exact v _ r.cut.symm d
    have v : mk L = mk ((InvertibleSheaf.relativeDifferentials K X).tensorProduct c.toInvertibleSheaf) :=
      LineBundleClass.mk_eq_mk_iff.mpr ⟨((InvertibleSheaf.relativeDifferentials K X).tensorProductObjIso c.toInvertibleSheaf).symm⟩
    rw [u,v,LineBundleClass.mk_tensorProduct,withPole,← LineBundleClass.inv_mk]
    rw [mul_inv_rev,mul_left_comm,mul_inv_cancel,mul_one]
  · intro b
    have i := (mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero _ (Opens.mem_top _)).mp b
    apply i
    have w := not_ne_iff.mp (mt (mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero
      (M:=L.obj) t (Opens.mem_top _)).mpr k)
    rw [← h]
    exact zero_under_map _ (includeIdeal (InvertibleSheaf.relativeDifferentials K X).obj p.ker) t w
end

section
/-! A test true away from finitely many rational images holds on a dense open -/
omit [GeometricallyConnected (X ↘ Spec (.of K))] [IsAlgClosed K] in
theorem onCurveOpen.of_finite {F : (Spec (.of K) ⟶ X) → Prop}
    (a : ∀ᶠ x : X in Filter.cofinite, ∀ p : Spec (.of K) ⟶ X,
      p ≫ (X ↘ Spec (.of K)) = 𝟙 _ → p (closedPoint K) = x → F p) : onCurveOpen K F := by
  classical
  let D := {x : X | ∃ p : Spec (.of K) ⟶ X,
      p ≫ (X ↘ Spec (.of K)) = 𝟙 _ ∧ p (closedPoint K) = x ∧ ¬F p}
  have t : D.Finite := by
    apply Set.Finite.subset (show {x : X | ¬ ∀ p : Spec (.of K) ⟶ X,
      p ≫ (X ↘ Spec (.of K)) = 𝟙 _ → p (closedPoint K) = x → F p}.Finite from a)
    rintro x ⟨p,h,e,n⟩ b
    exact n (b p h e)
  have c : IsClosed D := by
    have h (x : X) (hx : x ∈ D) : IsClosed ({x} : Set X) := by
      obtain ⟨q,hq,rfl,_⟩ := hx
      let : IsClosedImmersion q := q.isClosedImmersion_of_comp_eq_id hq
      have r : Set.range q = ({q (closedPoint K)} : Set X) :=
        Set.range_eq_singleton (fun i => congrArg q (Subsingleton.elim i _))
      rw [← r]
      exact q.isClosedEmbedding.isClosed_range
    simpa only [Set.biUnion_of_singleton] using t.isClosed_biUnion h
  refine ⟨⟨Dᶜ,c.isOpen_compl⟩,?_,fun q h v => Classical.byContradiction fun e => v ⟨q,h,rfl,e⟩⟩
  rintro ⟨q,h,e,_⟩
  let : X.IsCurveOver K := Scheme.IsCurveOver.of_smooth K X
  have dim := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) K
  exact (TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint dim.le).mp
    (Scheme.IsCurveOver.coheight_section_eq_one K h) e
end

section
/-! Every dense open test on the residual point holds for the pole at a general point -/
theorem onCurveOpen.residual_pole
    (g : HasGenus (X ↘ Spec (.of K)) 2)
    {F G : (Spec (.of K) ⟶ X) → Prop} (h : onCurveOpen K F)
    (t : ∀ (q r : Spec (.of K) ⟶ X) (c : q.ker.IsEffectiveCartier) (d : r.ker.IsEffectiveCartier),
      q ≫ (X ↘ Spec (.of K)) = 𝟙 _ → r ≫ (X ↘ Spec (.of K)) = 𝟙 _ →
        mk (withPole c) = mk (InvertibleSheaf.relativeDifferentials K X) * mk d.toInvertibleSheaf → F r → G q) :
    onCurveOpen K G := by
  classical
  let D := {x : X | ¬ ∀ r : Spec (.of K) ⟶ X,
    r ≫ (X ↘ Spec (.of K)) = 𝟙 _ → r (closedPoint K) = x → F r}
  have a : D.Finite := h.cofinite
  apply onCurveOpen.of_finite
  filter_upwards [canonical_avoid K g a.toFinset] with x hx
  intro q hq e
  have c := (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
    (s:=q) (f:=X ↘ Spec (.of K)) (hs:=hq)).isEffectiveCartier
  obtain ⟨r,d,u,w,s,n,y,z⟩ := canonical_residual K q hq g c
  apply t q r c d hq u w
  by_contra k
  apply z (hx s n (e ▸ y) r u _)
  exact a.mem_toFinset.mpr fun b => k (b _ u rfl)
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
