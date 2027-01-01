import EPIPaperICommonFastModelLiftPoles
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.CanonicalSection
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Basic
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing

/-! I, §7.1. One more pole gives a generating pair, using the horizontal section over the local base. -/

namespace EPI.Incidence.Coble.AlgebraicGerm.FastModel
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.ActualNormalConnecting
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TwoWeights.BinaryFrame
universe u
variable {K : Type u} [Field K]
open Scheme.Modules CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineSourceIso
open EPI.NativeBinaryClosedUnionHOne
variable {X Y Z C S : Scheme.{u}} {I J : X.IdealSheafData}

section
/-! I, §7.1. Vanishing after imposing the section gives one global generator along the entire horizontal mark. -/
variable {R : Type u} [CommRing R] [IsLocalRing R]
    {π : X ⟶ Spec (.of R)} {σ : Spec (.of R) ⟶ X}

theorem trivial_over_local (f : Y ⟶ Spec (.of R)) [IsIso f] (c : LineBundleClass Y) :
    c = 1 := by
  have k : LineBundleClass.pullback (inv f) c = 1 :=
    eq_one_of_forall_specializes IsLocalRing.specializes_closedPoint _
  have t := congrArg (LineBundleClass.pullback f) k
  rw [LineBundleClass.pullback_comp,IsIso.hom_inv_id,LineBundleClass.pullback_id,
    LineBundleClass.pullback_one] at t
  exact t

theorem generate_along_mark [IsClosedImmersion σ] (a : σ ≫ π = 𝟙 _) (L : InvertibleSheaf X)
    (v : Subsingleton (Cohomology (L.obj ⊗ σ.ker.sheaf) 1)) :
    ∃ u : Γ(L.obj,⊤), σ.ker.support.compl ⊔ L.obj.nonvanishingLocus u = ⊤ := by
  have : IsIso (σ.ker.subschemeι ≫ π) := σ.isIso_ker_subschemeι_comp a
  let M := (InvertibleSheaf.pullback σ.ker.subschemeι).obj L
  obtain ⟨t,ht⟩ := M.mk_eq_one_iff_exists_nonvanishingLocus_eq_top.mp
    (trivial_over_local (σ.ker.subschemeι ≫ π) _)
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  obtain ⟨u,h⟩ := σ.ker.subschemeι.exists_mapsTo_nonvanishingLocus_of_surjective_pullbackSectionsLE
    L (σ.ker.surjective_pullbackSectionsLE_of_subsingleton_cohomology_one E v) t
  refine ⟨u,top_unique ?_⟩
  intro x _
  by_cases hx : x ∈ (σ.ker.support : Set X)
  · right
    rw [← σ.ker.ker_subschemeι,TwoBranches.support_range] at hx
    obtain ⟨y,rfl⟩ := hx
    exact h y (by rw [ht];exact Set.mem_univ _)
  exact Or.inl hx
end

section
/-! I, §7.1. The canonical section and one lift give two sections without a common zero. -/
variable {R : Type u} [CommRing R] [IsLocalRing R]
    {π : X ⟶ Spec (.of R)} {σ : Spec (.of R) ⟶ X}

theorem pole_power (c : I.IsEffectiveCartier) (n : ℕ) :
    LineBundleClass.mk (poleLine c n) = ((LineBundleClass.mk c.toInvertibleSheaf) ^ n)⁻¹ :=
  congrArg Inv.inv (mk_toInvertibleSheaf_pow c n)

theorem one_fewer (c : I.IsEffectiveCartier) (n : ℕ) :
    Nonempty ((poleLine c (n+1)).obj ⊗ I.sheaf ≅ (poleLine c n).obj) := by
  have e : LineBundleClass.mk (poleLine c (n+1) ⊗ c.toInvertibleSheaf) =
      LineBundleClass.mk (poleLine c n) := by
    rw [mk_tensorObj,pole_power,pole_power,pow_succ]
    group
  obtain ⟨w⟩ := mk_eq_mk_iff.mp e
  exact ⟨w⟩

theorem canonical_open (c : I.IsEffectiveCartier) (n : ℕ) :
    ∃ u : Γ((poleLine c (n+1)).obj,⊤),
      (poleLine c (n+1)).obj.nonvanishingLocus u = I.support.compl := by
  refine ⟨(I^(n+1)).dualSheafSection,?_⟩
  exact (TauCeti.isEffectiveCartier_pow c (n+1)).nonvanishingLocus_dualSheafSection.trans
    (congrArg TopologicalSpace.Closeds.compl (support_pow _ _ (by omega)))

theorem generated_pair [IsClosedImmersion σ] (a : σ ≫ π = 𝟙 _)
    (c : σ.ker.IsEffectiveCartier) (n : ℕ)
    (v : Subsingleton (Cohomology (poleLine c n).obj 1)) :
    let L := poleLine c (n+1)
    ∃ u w : Γ(L.obj,⊤), L.obj.nonvanishingLocus u = σ.ker.support.compl ∧
      L.obj.nonvanishingLocus u ⊔ L.obj.nonvanishingLocus w = ⊤ := by
  intro L
  obtain ⟨u,hu⟩ := canonical_open c n
  obtain ⟨w,hw⟩ := generate_along_mark a L (cohomology_one_transfer (one_fewer c n).some v)
  exact ⟨u,w,hu,by rw [hu];exact hw⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
