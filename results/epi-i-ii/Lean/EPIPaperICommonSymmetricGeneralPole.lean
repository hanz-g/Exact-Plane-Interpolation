import EPIPaperICommonSymmetricSevenAndFive

/-! Two simultaneous jet tests and separation from prescribed pencil fibres on a dense open -/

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

section
/-! A nonempty open of test points and its stability under simultaneous conditions -/
variable [IsIntegral X]
open EPI.NativeLinePencilOrdinaryJetOpen EPI.NativeTwoSectionPointKernel EPI.NativeCurveFinitePointAvoidance
open EPI.Incidence.Coble.CurveEuler


/-- A test imposed on every rational point of some dense open of this curve. -/
def onCurveOpen (k : Type u) [Field k] [X.Over (Spec (.of k))]
    (F : (Spec (.of k) ⟶ X) → Prop) : Prop :=
  ∃ U : X.Opens, genericPoint X ∈ U ∧ ∀ q : Spec (.of k) ⟶ X,
    q ≫ (X ↘ Spec (.of k)) = 𝟙 _ → q (closedPoint k) ∈ U → F q

variable {F G : (Spec (.of K) ⟶ X) → Prop}

theorem onCurveOpen.and (f : onCurveOpen K F) (g : onCurveOpen K G) :
    onCurveOpen K fun q => F q ∧ G q := by
  obtain ⟨U,u,h⟩ := f
  obtain ⟨V,v,h'⟩ := g
  exact ⟨U ⊓ V, ⟨u,v⟩, fun q t z => ⟨h q t z.1, h' q t z.2⟩⟩

theorem onCurveOpen.transfer (f : onCurveOpen K F)
    (g : ∀ q : Spec (.of K) ⟶ X, q ≫ (X ↘ Spec (.of K)) = 𝟙 _ → F q → G q) :
    onCurveOpen K G := by
  obtain ⟨U,u,h⟩ := f
  exact ⟨U,u,fun q t z => g q t (h q t z)⟩

theorem generic_mem {D : X.Opens} (h : D ≠ ⊥) : genericPoint X ∈ D := by
  obtain ⟨x,hx⟩ := (Opens.ne_bot_iff_nonempty D).mp h
  let : Nonempty D := ⟨⟨x,hx⟩⟩
  exact Scheme.genericPoint_mem D
end

section
/-! A simultaneous open test avoids finitely many prescribed points and fails at most finitely often -/
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
open EPI.NativeLinePencilOrdinaryJetOpen EPI.NativeTwoSectionPointKernel EPI.NativeCurveFinitePointAvoidance
open EPI.Incidence.Coble.CurveEuler
variable (p r : Spec (.of K) ⟶ X) (L N : InvertibleSheaf X)

variable {F : (Spec (.of K) ⟶ X) → Prop}

theorem onCurveOpen.cofinite (f : onCurveOpen K F) :
    ∀ᶠ x : X in Filter.cofinite, ∀ q : Spec (.of K) ⟶ X,
      q ≫ (X ↘ Spec (.of K)) = 𝟙 _ → q (closedPoint K) = x → F q := by
  obtain ⟨U,u,h⟩ := f
  let : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of K))
  let : X.IsCurveOver K := Scheme.IsCurveOver.of_smooth K X
  have t := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) K
  have finite : ((U : Set X)ᶜ).Finite :=
    TauCeti.AlgebraicGeometry.Scheme.finite_of_isClosed_of_genericPoint_notMem
      t.le U.isOpen.isClosed_compl (fun e => e u)
  exact finite.subset fun x hx hxU => hx fun q hq e => h q hq (e.symm ▸ hxU)

theorem onCurveOpen.avoid [IsAlgClosed K] (f : onCurveOpen K F)
    (B : Finset X) (hB : ∀ x ∈ B, x ≠ genericPoint X) :
    ∃ q : Spec (.of K) ⟶ X, q ≫ (X ↘ Spec (.of K)) = 𝟙 _ ∧
      q (closedPoint K) ∉ B ∧ F q := by
  obtain ⟨U,u,h⟩ := f
  have ne : U ≠ ⊥ := fun e => (show genericPoint X ∈ (⊥ : X.Opens) from e ▸ u)
  obtain ⟨q,hq,t,s⟩ := actual_native_curve_rational_point_avoid_finite K U ne B hB
  exact ⟨q,hq,s,h q hq t⟩
end

section
/-! Generic length-two jet injectivity for any line bundle with two sections -/
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
open EPI.NativeLinePencilOrdinaryJetOpen EPI.NativeTwoSectionPointKernel EPI.NativeCurveFinitePointAvoidance
open EPI.Incidence.Coble.CurveEuler
variable [CharZero K] [IsAlgClosed K] [GeometricallyConnected (X ↘ Spec (.of K))]
  (p r : Spec (.of K) ⟶ X) (L N : InvertibleSheaf X)

theorem open_injective_jets (hL : finrank K Γ(L.obj,⊤) = 2) :
    onCurveOpen K fun q =>
      let j := (q.ker ^ 2).subschemeι
      Function.Injective (j.pullbackSectionsLE L.obj ⊤ ⊤ j.preimage_top.ge) := by
  let : Module.Finite K Γ(L.obj,⊤) := Module.finite_of_finrank_pos (by rw [hL]; decide)
  let b := finBasisOfFinrankEq K Γ(L.obj,⊤) hL
  have lin (c : K) : b 1 ≠ c • b 0 := by
    intro w
    have e := congrArg (b.coord 1) w
    rw [(b.coord 1).map_smul] at e
    simp [Basis.coord_apply, Basis.repr_self] at e
  obtain ⟨U,ne,_,jet⟩ :=
    actual_native_line_pencil_ordinary_jet_open K L (b 0) (b 1) (b.ne_zero 0) lin
  refine ⟨U, generic_mem ne, ?_⟩
  intro q _ hq j x y e
  let E := j.pullbackSectionsLE L.obj ⊤ ⊤ j.preimage_top.ge
  let z := x - y
  have hz : E z = 0 := (map_sub E x y).trans (sub_eq_zero.mpr e)
  have n := b.sum_repr z
  rw [Fin.sum_univ_two] at n
  obtain ⟨a,c⟩ := jet q hq (b.repr z 0) (b.repr z 1) ((congrArg E n).trans hz)
  apply sub_eq_zero.mp
  change z = 0
  rw [← n,a,c,zero_smul,zero_smul,add_zero]
end

section
/-! General points lie outside any specified fibre of the pencil -/
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
open EPI.NativeLinePencilOrdinaryJetOpen EPI.NativeTwoSectionPointKernel EPI.NativeCurveFinitePointAvoidance
open EPI.Incidence.Coble.CurveEuler
variable (p r : Spec (.of K) ⟶ X) (L N : InvertibleSheaf X)

/-- If the moving member vanishes at q, it misses the prescribed point p. -/
theorem open_separation (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : L.IsGloballyGenerated) (d : finrank K Γ(L.obj,⊤) = 2) :
    onCurveOpen K fun q =>
      q (closedPoint K) ≠ p (closedPoint K) ∧
      ∀ s : Γ(L.obj,⊤), s ≠ 0 → q (closedPoint K) ∉ L.obj.nonvanishingLocus s →
        p (closedPoint K) ∈ L.obj.nonvanishingLocus s := by
  obtain ⟨v,t,ht,gen⟩ := actual_native_two_section_point_kernel K L g d p hp
  have off := (v t).mp ((gen t).mpr ⟨1,one_smul K t⟩)
  refine ⟨L.obj.nonvanishingLocus t, generic_mem ?_, ?_⟩
  · exact fun e => ht ((nonvanishingLocus_eq_bot_iff t).mp e)
  intro q hq h
  refine ⟨fun e => off (e ▸ h), ?_⟩
  intro s hs z
  by_contra w
  obtain ⟨c,hc⟩ := (gen s).mp ((v s).mpr w)
  have ne : c ≠ 0 := fun e => hs (hc.symm.trans (by rw [e,zero_smul]))
  obtain ⟨v',t',_,gen'⟩ := actual_native_two_section_point_kernel K L g d q hq
  obtain ⟨a,ha⟩ := (gen' s).mp ((v' s).mpr z)
  apply (v' t).mp _ h
  apply (gen' t).mpr
  exact ⟨c⁻¹ * a, by rw [mul_smul,ha,← hc,inv_smul_smul₀ ne]⟩
end

section
/-! A general simple member misses the marked and auxiliary points and passes both jet tests -/
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
open EPI.NativeLinePencilOrdinaryJetOpen EPI.NativeTwoSectionPointKernel EPI.NativeCurveFinitePointAvoidance
open EPI.Incidence.Coble.CurveEuler
variable [CharZero K] [IsAlgClosed K] [GeometricallyConnected (X ↘ Spec (.of K))]
  (p r : Spec (.of K) ⟶ X) (L N : InvertibleSheaf X)

theorem open_simple_pole (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (hr : r ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : L.IsGloballyGenerated)
    (d : finrank K Γ(L.obj,⊤) = 2) (e : finrank K Γ(N.obj,⊤) = 2) :
    onCurveOpen K fun q =>
      q (closedPoint K) ≠ p (closedPoint K) ∧ q (closedPoint K) ≠ r (closedPoint K) ∧
      let i := (q.ker ^ 1).subschemeι
      let j := (q.ker ^ 2).subschemeι
      Function.Injective (j.pullbackSectionsLE L.obj ⊤ ⊤ j.preimage_top.ge) ∧
      Function.Injective (j.pullbackSectionsLE N.obj ⊤ ⊤ j.preimage_top.ge) ∧
      ∃ l : Γ(L.obj,⊤), i.pullbackSectionsLE L.obj ⊤ ⊤ i.preimage_top.ge l = 0 ∧
        j.pullbackSectionsLE L.obj ⊤ ⊤ j.preimage_top.ge l ≠ 0 ∧
        p (closedPoint K) ∈ L.obj.nonvanishingLocus l ∧
        r (closedPoint K) ∈ L.obj.nonvanishingLocus l ∧
        ((L.obj.nonvanishingLocus l : Set X)ᶜ).Finite := by
  have a := (open_injective_jets L d).and (open_injective_jets N e)
  have b := (open_separation p L hp g d).and (open_separation r L hr g d)
  apply (a.and b).transfer
  rintro q hq ⟨⟨j,k⟩,⟨n,w⟩,m,v⟩
  obtain ⟨s,l,hl,gen⟩ := actual_native_two_section_point_kernel K L g d q hq
  have h := (gen l).mpr ⟨1,one_smul K l⟩
  have z := (s l).mp h
  refine ⟨n,m,j,k,l,h,?_,w l hl z,v l hl z,
    (actual_native_line_nonzero_section_finite_zero_support K L l hl).1⟩
  exact fun t => hl (j (t.trans (map_zero
    ((q.ker ^ 2).subschemeι.pullbackSectionsLE L.obj ⊤ ⊤
      (q.ker ^ 2).subschemeι.preimage_top.ge)).symm))
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
