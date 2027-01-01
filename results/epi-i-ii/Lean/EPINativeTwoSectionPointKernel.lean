import EPINativeSpatialPointLineExtension
import EPINativeOriginalCrossingSpatialThickening
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The actual unique kernel line in a globally generated two-dimensional
native section space at a rational point. The target rank one comes from
the literal spatial first point, and the vanishing criterion is the
actual section restriction, not an abstract point functional. -/
namespace EPI.NativeTwoSectionPointKernel
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u

theorem actual_native_two_section_point_kernel
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    (L : InvertibleSheaf X) (hGen : L.IsGloballyGenerated)
    (hTwo : Module.finrank k Γ(L.obj,⊤) = 2)
    (q : Spec (.of k) ⟶ X) (hq : q ≫ (X ↘ Spec (.of k)) = 𝟙 _) :
    let j := (q.ker^1).subschemeι
    let z := q (IsLocalRing.closedPoint k)
    (∀ t : Γ(L.obj,⊤),
      j.pullbackSectionsLE L.obj ⊤ ⊤ j.preimage_top.ge t = 0 ↔
        z ∉ L.obj.nonvanishingLocus t) ∧
      ∃ s : Γ(L.obj,⊤), s ≠ 0 ∧
        ∀ t : Γ(L.obj,⊤),
          j.pullbackSectionsLE L.obj ⊤ ⊤ j.preimage_top.ge t = 0 ↔
            ∃ c : k, c • s = t := by
  let J := q.ker^1
  let j := J.subschemeι
  let f := X ↘ Spec (.of k)
  let z : X := q (IsLocalRing.closedPoint k)
  let : J.subscheme.Over (Spec (.of k)) := ⟨j ≫ f⟩
  let : j.IsOver (Spec (.of k)) := ⟨rfl⟩
  let : IsSeparated f := inferInstanceAs (IsSeparated (X ↘ Spec (.of k)))
  let : IsClosedImmersion q := q.isClosedImmersion_of_comp_eq_id hq
  have hIso : ∀ I : X.IdealSheafData, I = q.ker → IsIso (I.subschemeι ≫ f) := by
    intro I hI
    subst I
    exact q.isIso_ker_subschemeι_comp hq
  let d : J.subscheme ⟶ Spec (.of k) := j ≫ f
  let : IsIso d := hIso J (pow_one _)
  let e₀ : J.subscheme ≅ Spec (.of k) := asIso d
  let : IsIntegral J.subscheme := IsIntegral.of_isIso e₀.inv
  let : Algebra k Γ(J.subscheme,⊤) := (baseRingToGlobalSections k J.subscheme).toAlgebra
  have hLen : J.IsEffectiveCartier ∧ IsFinite (j ≫ f) ∧
      Module.Finite k Γ(J.subscheme,⊤) ∧ Module.finrank k Γ(J.subscheme,⊤) = 1 :=
    EPI.NativeSpatialMarkedCurveLength.actual_native_smooth_curve_rational_section_spatial_length
      k f q hq 1
  let : Module.Finite k Γ(J.subscheme,⊤) := hLen.2.2.1
  let S : ShortComplex X.Modules :=
    ShortComplex.mk (biprod.inl : L.obj ⟶ L.obj ⊞ L.obj)
      (biprod.snd : L.obj ⊞ L.obj ⟶ L.obj) (by simp)
  have hS : S.ShortExact := (ShortComplex.Splitting.ofHasBinaryBiproduct L.obj L.obj).shortExact
  let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₁ :=
    inferInstanceAs (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L.obj)
  let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃ :=
    inferInstanceAs (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L.obj)
  obtain ⟨_,⟨e₁⟩,_⟩ :=
    EPI.NativeSpatialPointLineExtension.actual_native_spatial_point_power_line_extension_split
      k q 1 (by decide) S hS
  let F := Scheme.Modules.pullback j
  let G := sectionsFunctor (⊤ : J.subscheme.Opens)
  let eR : Γ(J.subscheme,⊤) ≃ₗ[Γ(J.subscheme,⊤)] Γ(F.obj L.obj,⊤) :=
    (G.mapIso e₁).toLinearEquiv
  let eK : Γ(J.subscheme,⊤) ≃ₗ[k] Γ(F.obj L.obj,⊤) :=
    { toEquiv := eR.toEquiv
      map_add' := eR.map_add
      map_smul' := by
        intro a x
        change eR (baseRingToGlobalSections k J.subscheme a • x) =
          baseRingToGlobalSections k J.subscheme a • eR x
        exact eR.map_smul _ _ }
  let : Module.Finite k Γ(F.obj L.obj,⊤) := Module.Finite.equiv eK
  have hT : Module.finrank k Γ(F.obj L.obj,⊤) = 1 :=
    eK.finrank_eq.symm.trans hLen.2.2.2
  have hRange : Set.range q = ({z} : Set X) :=
    Set.range_eq_singleton (fun x => congrArg q (Subsingleton.elim x (IsLocalRing.closedPoint k)))
  have hClosed : IsClosed ({z} : Set X) := hRange ▸ q.isClosedEmbedding.isClosed_range
  have hjRange : Set.range j = ({z} : Set X) := by
    change Set.range J.subschemeι = {z}
    rw [range_subschemeι,support_pow _ 1 (by decide),Scheme.Hom.support_ker,
      hRange,hClosed.closure_eq]
  obtain ⟨y,hy⟩ := (show z ∈ Set.range j from hjRange.symm ▸ Set.mem_singleton z)
  have hj (x : J.subscheme) : j x = z := by
    have h : j x ∈ ({z} : Set X) := hjRange ▸ Set.mem_range_self x
    exact Set.mem_singleton_iff.mp h
  let : Module Γ(X,⊤) Γ(L.obj,⊤) :=
    inferInstanceAs (Module Γ(X,⊤) ((sectionsFunctor (⊤ : X.Opens)).obj L.obj))
  let : Module Γ(J.subscheme,⊤) Γ(F.obj L.obj,⊤) :=
    inferInstanceAs (Module Γ(J.subscheme,⊤)
      ((sectionsFunctor (⊤ : J.subscheme.Opens)).obj (F.obj L.obj)))
  let : Module.Finite k Γ(L.obj,⊤) := Module.finite_of_finrank_pos (by rw [hTwo]; decide)
  let ev := j.pullbackSectionsLE L.obj ⊤ ⊤ j.preimage_top.ge
  have hScalar (a : k) :
      (j.appLE ⊤ ⊤ j.preimage_top.ge).hom (baseRingToGlobalSections k X a) =
        baseRingToGlobalSections k J.subscheme a := by
    have hEq : j.appLE ⊤ ⊤ j.preimage_top.ge = j.appTop := j.appLE_eq_app
    exact (congrArg (fun u : Γ(X,⊤) ⟶ Γ(J.subscheme,⊤) =>
      u.hom (baseRingToGlobalSections k X a)) hEq).trans
        (j.appTop_baseRingToGlobalSections (R := k) a)
  let evK : Γ(L.obj,⊤) →ₗ[k] Γ(F.obj L.obj,⊤) :=
    { toFun := ev
      map_add' := map_add ev
      map_smul' := fun a x => by
        change ev (baseRingToGlobalSections k X a • x) =
          baseRingToGlobalSections k J.subscheme a • ev x
        exact (ev.map_smulₛₗ _ _).trans
          (congrArg (fun c : Γ(J.subscheme,⊤) => c • ev x) (hScalar a)) }
  have hVan (t : Γ(L.obj,⊤)) : ev t = 0 ↔ z ∉ L.obj.nonvanishingLocus t := by
    let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible J.subscheme (F.obj L.obj) :=
      inferInstanceAs (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible J.subscheme
        ((InvertibleSheaf.pullback j).obj L).obj)
    have hNat : (F.obj L.obj).nonvanishingLocus (ev t) =
        j ⁻¹ᵁ L.obj.nonvanishingLocus t := j.nonvanishingLocus_pullbackSectionsLE_top t
    constructor
    · intro h hz
      have hyN : y ∈ (F.obj L.obj).nonvanishingLocus (ev t) :=
        (congrArg (fun O : J.subscheme.Opens => y ∈ O) hNat).mpr
          (j.mem_preimage.mpr (hy.symm ▸ hz))
      rw [h,Scheme.Modules.nonvanishingLocus_zero] at hyN
      exact hyN
    · intro hn
      have hbot : (F.obj L.obj).nonvanishingLocus (ev t) = ⊥ := by
        rw [hNat]
        apply bot_unique
        intro x hx
        change j x ∈ L.obj.nonvanishingLocus t at hx
        exact (hn ((hj x) ▸ hx)).elim
      exact (Scheme.Modules.nonvanishingLocus_eq_bot_iff (ev t)).mp hbot
  obtain ⟨v,hv⟩ := hGen z
  have hEv : evK v ≠ 0 := fun h => (hVan v).mp h hv
  have hSurj : Function.Surjective evK := by
    intro w
    obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' (K := k) (evK v) hEv).mp hT w
    exact ⟨c • v,(evK.map_smul c v).trans hc⟩
  have hRK := LinearMap.finrank_range_add_finrank_ker evK
  rw [LinearMap.range_eq_top.mpr hSurj,finrank_top,hT,hTwo] at hRK
  have hDim : Module.finrank k evK.ker = 1 := by omega
  let : Module.Finite k evK.ker := inferInstance
  obtain ⟨s,hs⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k) (M := evK.ker)).mp
    (by rw [hDim]; decide)
  have hs' : s.val ≠ 0 := fun h => hs (Subtype.ext h)
  refine ⟨hVan,s.val,hs',?_⟩
  intro t
  constructor
  · intro ht
    let w : evK.ker := ⟨t,ht⟩
    obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' (K := k) s hs).mp hDim w
    exact ⟨c,congrArg (fun z : evK.ker => z.val) hc⟩
  · rintro ⟨c,rfl⟩
    change evK (c • s.val) = 0
    exact (evK.map_smul c s.val).trans
      ((congrArg (fun x : Γ(F.obj L.obj,⊤) => c • x) s.property).trans (smul_zero c))

end
end EPI.NativeTwoSectionPointKernel
