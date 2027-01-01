import TauCeti.AlgebraicGeometry.Curves.HighDegree
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import EPIPaperIPencilZeros
/-! Actual curve geometry for choosing and matching a nowhere-zero pole-row
section. Global generation follows from native point Cartier restriction
and high-degree vanishing; simultaneous generation uses the existing
algebraic cofinite pencil test on actual residue fibres. Finite zero support
and actual rational-point avoidance are proved on the same scheme. -/
namespace EPI.NativeCurveFinitePointAvoidance
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MonoidalCategory Filter
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open scoped AlgebraicGeometry
universe u

theorem actual_native_high_degree_line_globally_generated
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X]
    [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    (L : InvertibleSheaf X)
    (hL : 2 * (Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) : ℤ)
      ≤ L.eulerDegree k) :
    L.IsGloballyGenerated := by
  let f := X ↘ Spec (.of k)
  let : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  let : LocallyOfFiniteType f := inferInstance
  let : JacobsonSpace ↥X := LocallyOfFiniteType.jacobsonSpace f
  let : IsSeparated f := inferInstanceAs (IsSeparated (X ↘ Spec (.of k)))
  let : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 f :=
    TauCeti.AlgebraicGeometry.relativeDimensionLE_of_smoothOfRelativeDimension 1 f
  let : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper k (InvertibleSheaf.trivial X).obj 0
  let : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 1) :=
    Scheme.Modules.finite_cohomology_of_isProper k (InvertibleSheaf.trivial X).obj 1
  apply InvertibleSheaf.isGloballyGenerated_iff_forall_isClosed.mpr
  intro x hx
  let p := pointOfClosedPoint f x hx
  have hp : p ≫ f = 𝟙 _ := pointOfClosedPoint_comp f x hx
  let : IsClosedImmersion p := p.isClosedImmersion_of_comp_eq_id hp
  let I := p.ker
  let j := I.subschemeι
  have hI : I.IsEffectiveCartier :=
    (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
      (s := p) (f := f) (hs := hp)).isEffectiveCartier
  let : IsIso (j ≫ f) := p.isIso_ker_subschemeι_comp hp
  let : IsIso (I.subschemeι ≫ X ↘ Spec (.of k)) :=
    inferInstanceAs (IsIso (j ≫ f))
  have hDeg : hI.toInvertibleSheaf.eulerDegree k = -1 :=
    hI.eulerDegree_toInvertibleSheaf_eq_neg_one_of_isIso k I
  let A := L.tensorProduct hI.toInvertibleSheaf
  have hA : A.eulerDegree k = L.eulerDegree k - 1 := by
    change (L.tensorProduct hI.toInvertibleSheaf).eulerDegree k = _
    simp only [InvertibleSheaf.eulerDegree_tensorProduct,hDeg,sub_eq_add_neg]
  have hLt : 2 * (Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) : ℤ) - 2 <
      A.eulerDegree k := by omega
  have hVan : Subsingleton (Cohomology A.obj 1) :=
    InvertibleSheaf.subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree A hLt
  let eA : A.obj ≅ L.obj ⊗ I.sheaf := InvertibleSheaf.tensorProductObjIso L hI.toInvertibleSheaf
  have hVan' : Subsingleton (Cohomology (L.obj ⊗ I.sheaf) 1) :=
    (Scheme.Modules.subsingleton_cohomology_congr eA 1).mp hVan
  let V := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  have hEval := I.surjective_pullbackSectionsLE_of_subsingleton_cohomology_one V hVan'
  let : IsAffine I.subscheme := isAffine_of_isAffineHom (j ≫ f)
  let N := (InvertibleSheaf.pullback j).obj L
  let z : ↥(Spec (.of k)) := IsLocalRing.closedPoint k
  let y : I.subscheme := p.toImage z
  have hy : j y = x := by
    have h : p.toImage ≫ j = p := p.toImage_imageι
    exact (congrArg (fun g : Spec (.of k) ⟶ X => g z) h).trans
      (pointOfClosedPoint_apply f x hx z)
  obtain ⟨s',hs'⟩ := N.isGloballyGenerated_of_isAffine y
  obtain ⟨s,hs⟩ := hEval s'
  have hEq : ((Scheme.Modules.pullback j).obj L.obj).nonvanishingLocus
      (j.pullbackSectionsLE L.obj ⊤ ⊤ j.preimage_top.ge s) =
      j ⁻¹ᵁ L.obj.nonvanishingLocus s :=
    j.nonvanishingLocus_pullbackSectionsLE_top (M := L.obj) s
  have hs'' : y ∈ ((Scheme.Modules.pullback j).obj L.obj).nonvanishingLocus
      (j.pullbackSectionsLE L.obj ⊤ ⊤ j.preimage_top.ge s) :=
    (congrArg (fun z : Γ((Scheme.Modules.pullback j).obj L.obj,⊤) =>
      y ∈ ((Scheme.Modules.pullback j).obj L.obj).nonvanishingLocus z) hs).mpr hs'
  have hpull := (congrArg (fun U : I.subscheme.Opens => y ∈ U) hEq).mp hs''
  exact ⟨s,hy ▸ j.mem_preimage.mp hpull⟩


theorem actual_native_globally_generated_line_finite_nonvanishing
    (k : Type u) [Field k] [Infinite k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (L : InvertibleSheaf X)
    (hL : L.IsGloballyGenerated) (F : Finset X) :
    ∃ s : Γ(L.obj,⊤), ∀ x ∈ F, x ∈ L.obj.nonvanishingLocus s := by
  classical
  have avoid (s t : Γ(L.obj,⊤)) (x : X)
      (h : x ∈ L.obj.nonvanishingLocus s ∨ x ∈ L.obj.nonvanishingLocus t) :
      ∀ᶠ c : k in cofinite, x ∈ L.obj.nonvanishingLocus (s + c • t) := by
    let p := X.fromSpecResidueField x
    let Z := Spec (X.residueField x)
    let N : Z.Modules := (Scheme.Modules.pullback p).obj L.obj
    let htop : (⊤ : Z.Opens) ≤ p ⁻¹ᵁ (⊤ : X.Opens) :=
      p.preimage_top.ge
    let ev := p.pullbackSectionsLE L.obj ⊤ ⊤ htop
    let a : k →+* Γ(Z,⊤) := (p.appLE ⊤ ⊤ htop).hom.comp (baseRingToGlobalSections k X)
    let : Module k Γ(N,⊤) := Module.compHom _ a
    have hNV (u : Γ(L.obj,⊤)) : x ∈ L.obj.nonvanishingLocus u ↔ ev u ≠ 0 :=
      L.obj.mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero u (Opens.mem_top x)
    have hV : ev s ≠ 0 ∨ ev t ≠ 0 := h.imp (hNV s).mp (hNV t).mp
    have hV' (c : k) : ev (s + c • t) = ev s + c • ev t :=
      (map_add ev _ _).trans (congrArg (ev s + ·)
        ((congrArg ev (Scheme.Modules.base_smul_globalSections k X L.obj c t)).trans
          (ev.map_smulₛₗ _ _)))
    filter_upwards [EPI.MovingZero.avoid_one hV] with c hc
    exact (hNV _).mpr (fun hcz => hc ((hV' c).symm.trans hcz))
  induction F using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x F hx ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := hL x
    have hAll (y : X) (hy : y ∈ insert x F) :
        ∀ᶠ c : k in cofinite, y ∈ L.obj.nonvanishingLocus (s + c • t) := by
      rcases Finset.mem_insert.mp hy with rfl | h
      · exact avoid s t y (Or.inr ht)
      · exact avoid s t y (Or.inl (hs y h))
    obtain ⟨c,hc⟩ := ((eventually_all_finset (insert x F)).mpr hAll).exists
    exact ⟨s+c • t,hc⟩


theorem actual_native_line_nonzero_section_finite_zero_support
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    (L : InvertibleSheaf X) (s : Γ(L.obj,⊤)) (hs : s ≠ 0) :
    ((L.obj.nonvanishingLocus s : Set X)ᶜ).Finite ∧
      (∀ x ∉ L.obj.nonvanishingLocus s, x ≠ genericPoint X) := by
  let f := X ↘ Spec (.of k)
  let : IsNoetherian X := isNoetherian_of_finiteType f
  let : TopologicalSpace.NoetherianSpace ↥X := inferInstance
  let : X.IsCurveOver k := Scheme.IsCurveOver.of_smooth k X
  have hDim := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k
  let U := L.obj.nonvanishingLocus s
  have hU : U ≠ ⊥ := fun h => hs ((L.obj.nonvanishingLocus_eq_bot_iff s).mp h)
  obtain ⟨y,hy⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty U).mp hU
  let : Nonempty U := ⟨⟨y,hy⟩⟩
  have hη : genericPoint X ∈ U := Scheme.genericPoint_mem U
  exact ⟨TauCeti.AlgebraicGeometry.Scheme.finite_of_isClosed_of_genericPoint_notMem
    hDim.le U.isOpen.isClosed_compl (fun h => h hη),
    fun x hx h => hx (h ▸ hη)⟩


theorem actual_native_curve_rational_point_avoid_finite
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    (O : X.Opens) (hO : O ≠ ⊥) (F : Finset X)
    (hF : ∀ x ∈ F, x ≠ genericPoint X) :
    ∃ q : Spec (.of k) ⟶ X, q ≫ (X ↘ Spec (.of k)) = 𝟙 _ ∧
      q (IsLocalRing.closedPoint k) ∈ O ∧ q (IsLocalRing.closedPoint k) ∉ F := by
  classical
  let : X.IsCurveOver k := Scheme.IsCurveOver.of_smooth k X
  have hDim := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k
  have hEq : (F : Set X) = ⋃ x ∈ F, ({x} : Set X) := by ext x; simp
  have hClosed : IsClosed (F : Set X) := by
    rw [hEq]
    exact isClosed_biUnion_finset fun x hx =>
      TauCeti.AlgebraicGeometry.Scheme.isClosed_singleton_of_ne_genericPoint hDim.le (hF x hx)
  obtain ⟨y,hy⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty O).mp hO
  let : Nonempty O := ⟨⟨y,hy⟩⟩
  let W : X.Opens := O ⊓ ⟨(F : Set X)ᶜ,hClosed.isOpen_compl⟩
  have hη : genericPoint X ∈ W := ⟨Scheme.genericPoint_mem O,fun h => hF _ h rfl⟩
  let f := X ↘ Spec (.of k)
  let : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  let : LocallyOfFiniteType f := inferInstance
  let : JacobsonSpace ↥X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨x,hx,hxc⟩ := nonempty_inter_closedPoints (Z := (W : Set X))
    ⟨genericPoint X,hη⟩ W.isOpen.isLocallyClosed
  have hc : IsClosed ({x} : Set X) := hxc
  let q := pointOfClosedPoint f x hc
  have hq : q ≫ f = 𝟙 _ := pointOfClosedPoint_comp f x hc
  let z : ↥(Spec (.of k)) := IsLocalRing.closedPoint k
  have hqX : q z = x := pointOfClosedPoint_apply f x hc z
  exact ⟨q,hq,hqX.symm ▸ hx.1,hqX.symm ▸ hx.2⟩


end
end EPI.NativeCurveFinitePointAvoidance
