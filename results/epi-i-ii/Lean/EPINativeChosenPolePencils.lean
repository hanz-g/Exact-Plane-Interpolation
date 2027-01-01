import EPINativeCanonicalOrdinaryPole
import EPINativeOrdinaryPoleSection
import EPINativeTriplePoleGeneration
import TauCeti.AlgebraicGeometry.Curves.HighDegree
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic

/-! Choose the actual ordinary pole on the given marked genus-two curve.
Retain its canonical double-jet test, the actual triple point ideal,
disjointness from the given triple mark, the globally generated first
degree-three line, and the second literal degree-three line. Unlike
the earlier double-point theorem, this choice does not choose R₁ or θ.
The next actual moving-section construction may choose R₁ in both
ordinary loci and then match θ using the very same pole. -/
namespace EPI.NativeChosenPolePencils
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open scoped AlgebraicGeometry
universe u

theorem actual_native_chosen_pole_pencils
    (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
    [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    (p : Spec (.of k) ⟶ X)
    (hp : p ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (hg : Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) = 2)
    (M : InvertibleSheaf X) (hm : M.eulerDegree k = 9)
    (hD : (p.ker^3).IsEffectiveCartier)
    (hd : hD.toInvertibleSheaf.eulerDegree k = -3) :
    ∃ q₀ : Spec (.of k) ⟶ X, q₀ ≫ (X ↘ Spec (.of k)) = 𝟙 _ ∧
      q₀ (IsLocalRing.closedPoint k) ≠ p (IsLocalRing.closedPoint k) ∧
      Function.Injective ((q₀.ker^2).subschemeι.pullbackSectionsLE
        (InvertibleSheaf.relativeDifferentials k X).obj ⊤ ⊤
        (q₀.ker^2).subschemeι.preimage_top.ge) ∧
      ∃ hE : (q₀.ker^3).IsEffectiveCartier, hE.toInvertibleSheaf.eulerDegree k = -3 ∧
        (p.ker^3).comap (q₀.ker^3).subschemeι = ⊤ ∧
        let L := hE.toInvertibleSheaf.dual
        let N := (M.tensorProduct hD.toInvertibleSheaf).tensorProduct hE.toInvertibleSheaf
        L.IsGloballyGenerated ∧
        Module.finrank k Γ(L.obj,⊤) = 2 ∧
        Module.finrank k Γ(N.obj,⊤) = 2 ∧
        ∃ s : Γ(L.obj,⊤), q₀ (IsLocalRing.closedPoint k) ∈ L.obj.nonvanishingLocus s := by
  let f := X ↘ Spec (.of k)
  let : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  let : IsSeparated f := inferInstanceAs (IsSeparated (X ↘ Spec (.of k)))
  let : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 f :=
    TauCeti.AlgebraicGeometry.relativeDimensionLE_of_smoothOfRelativeDimension 1 f
  let : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper k (InvertibleSheaf.trivial X).obj 0
  let : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 1) :=
    Scheme.Modules.finite_cohomology_of_isProper k (InvertibleSheaf.trivial X).obj 1
  obtain ⟨q₀,hq₀,hn,hCan⟩ :=
    EPI.NativeCanonicalOrdinaryPole.actual_native_genus_two_canonical_ordinary_pole
      k p hp hg
  let : IsClosedImmersion p := p.isClosedImmersion_of_comp_eq_id hp
  let : IsClosedImmersion q₀ := q₀.isClosedImmersion_of_comp_eq_id hq₀
  obtain ⟨_,_,hE,_,_,he,_,hL,s,hs⟩ :=
    EPI.NativeOrdinaryPoleSection.actual_native_genus_two_ordinary_pole_nonzero_section
      k q₀ hq₀ hg hCan
  obtain ⟨hNonzero,hGen,_⟩ :=
    EPI.NativeTriplePoleGeneration.actual_native_triple_pole_globally_generated
      k f q₀ hq₀ hE s hs
  let D := p.ker^3
  let E := q₀.ker^3
  let j := E.subschemeι
  have supportPoint (v : Spec (.of k) ⟶ X) [IsClosedImmersion v] :
      ((v.ker^3).support : Set X) = {v (IsLocalRing.closedPoint k)} := by
    let z := v (IsLocalRing.closedPoint k)
    have hRange : Set.range v = ({z} : Set X) :=
      Set.range_eq_singleton (fun t => congrArg v (Subsingleton.elim t (IsLocalRing.closedPoint k)))
    have hClosed : IsClosed ({z} : Set X) := hRange ▸ v.isClosedEmbedding.isClosed_range
    rw [support_pow _ 3 (by decide),Scheme.Hom.support_ker,hRange,hClosed.closure_eq]
  have hDS : (D.support : Set X) = {p (IsLocalRing.closedPoint k)} := supportPoint p
  have hES : (E.support : Set X) = {q₀ (IsLocalRing.closedPoint k)} := supportPoint q₀
  have hDE : D.comap j = ⊤ := by
    have hSup : D ⊔ E = ⊤ := by
      rw [sup_eq_top_iff_disjoint_support,disjoint_iff]
      apply bot_unique
      intro u hu
      have h₁ : u ∈ (D.support : Set X) := hu.1
      have h₂ : u ∈ (E.support : Set X) := hu.2
      rw [hDS,Set.mem_singleton_iff] at h₁
      rw [hES,Set.mem_singleton_iff] at h₂
      exact (hn (h₂.symm.trans h₁)).elim
    have hEbot : E.comap j = ⊥ :=
      (E.le_ker_iff_comap_eq_bot j).mp E.ker_subschemeι.ge
    have h := congrArg (fun C : X.IdealSheafData => C.comap j) hSup
    simpa only [comap_sup,hEbot,sup_bot_eq,comap_top] using h
  let W := M.tensorProduct hD.toInvertibleSheaf
  let N := W.tensorProduct hE.toInvertibleSheaf
  have hW : W.eulerDegree k = 6 := by
    change (M.tensorProduct hD.toInvertibleSheaf).eulerDegree k = 6
    rw [InvertibleSheaf.eulerDegree_tensorProduct,hm,hd]
    norm_num
  have hN : N.eulerDegree k = 3 := by
    change (W.tensorProduct hE.toInvertibleSheaf).eulerDegree k = 3
    rw [InvertibleSheaf.eulerDegree_tensorProduct,hW,he]
    norm_num
  have hgt : 2 * (Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) : ℤ) - 2 <
      N.eulerDegree k := by rw [hg,hN]; norm_num
  have h := InvertibleSheaf.finrank_cohomology_zero_eq_eulerDegree_add_one_sub_genus_of_smooth N hgt
  rw [hg,hN] at h
  have h' : Module.finrank k (Cohomology N.obj 0) = 2 := by omega
  have hNΓ : Module.finrank k Γ(N.obj,⊤) = 2 :=
    (cohomologyZeroBaseLinearEquiv k X N.obj).finrank_eq.symm.trans h'
  exact ⟨q₀,hq₀,hn,hCan,hE,he,hDE,hGen,hL,hNΓ,s,hNonzero⟩

end
end EPI.NativeChosenPolePencils
