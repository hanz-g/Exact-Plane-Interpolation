import BiranIINativeCentralCycleCoherentRankDegree
import BiranIINativeCentralCycleFiniteDevissage
import BiranIINativeCentralCycleFiniteSupport
import TauCeti.AlgebraicGeometry.Curves.Basic
import TauCeti.Topology.KrullDimension.Irreducible

/-! Paper II Proposition 2.1: the effective central one-cycle degree
formula on the same actual proper possibly nonreduced central curve.
The finite filtration and actual coherent generic ranks choose all
multiplicities before the line being tested. Point components have
degree zero, so only actual one-dimensional components with positive
integer multiplicity are retained. -/
namespace BiranII.NativeCentralCycleEffectiveDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.IdealSheafData
open BiranII.NativeCentralCycleComponentRoster BiranII.NativeCentralCycleFiniteDevissage
open BiranII.NativeCentralCycleCoherentRankDegree BiranII.NativeCentralCycleEulerStep
open BiranII.NativeCentralCycleFiniteSupport
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]

def centralReducedComponentDegree (L : InvertibleSheaf X)
    (i : irreducibleComponents X) : ℤ :=
  let P := originalReducedComponentIdeal X i
  letI : P.subscheme.Over (Spec (CommRingCat.of k)) :=
    ⟨P.subschemeι ≫ X ↘ Spec (CommRingCat.of k)⟩
  ((InvertibleSheaf.pullback P.subschemeι).obj L).eulerDegree k

private theorem point_degree_zero {C : Scheme.{u}}
    [C.Over (Spec (CommRingCat.of k))]
    [LocallyOfFiniteType (C ↘ Spec (CommRingCat.of k))] [IsIntegral C]
    (hC : topologicalKrullDim C = 0) (L : InvertibleSheaf C) :
    L.eulerDegree k = 0 := by
  let _ : Subsingleton C := TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mp hC
  let M : C.Modules := SheafOfModules.unit C.ringCatSheaf
  let _ : M.IsFinitePresentation := inferInstance
  have hfin : {x : C | Nontrivial (M.presheaf.stalk x)}.Finite := Set.toFinite _
  obtain ⟨e⟩ := actual_native_central_cycle_finite_support_twist k M L hfin
  let e' : L.obj ≅ M := (ρ_ L.obj).symm ≪≫ e
  rw [InvertibleSheaf.eulerDegree_eq_sub_unit]
  change eulerCharBelow k C L.obj 2 - eulerCharBelow k C M 2 = 0
  rw [eulerCharBelow_congr k e' 2,sub_self]

variable [IsProper (X ↘ Spec (CommRingCat.of k))]
variable (hDim : topologicalKrullDim X ≤ 1)
include hDim

private theorem component_term_rank
    (a : irreducibleComponents X × X.IdealSheafData) :
    ∃ r : ℕ, ∀ L : InvertibleSheaf X,
      centralRestrictedEulerTerm k L.obj a =
        (r : ℤ) * centralReducedComponentDegree k L a.1 := by
  let _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (CommRingCat.of k))
  let P := originalReducedComponentIdeal X a.1
  let i := P.subschemeι
  let _ : P.subscheme.Over (Spec (CommRingCat.of k)) :=
    ⟨i ≫ X ↘ Spec (CommRingCat.of k)⟩
  let _ : IsProper (P.subscheme ↘ Spec (CommRingCat.of k)) :=
    inferInstanceAs (IsProper (i ≫ X ↘ Spec (CommRingCat.of k)))
  let _ : IsIntegral P.subscheme := isIntegral_subscheme_vanishingIdeal a.1.property.1
  have hP : topologicalKrullDim P.subscheme ≤ 1 :=
    i.isEmbedding.isInducing.topologicalKrullDim_le.trans hDim
  let _ : a.2.sheaf.IsFinitePresentation :=
    (isPseudoCoherent_of_isLocallyNoetherian a.2.sheaf).isFinitePresentation
  let N := (Scheme.Modules.pullback i).obj a.2.sheaf
  let _ : N.IsFinitePresentation := inferInstance
  obtain ⟨r,_,_,_,_,hr⟩ :=
    actual_native_central_cycle_coherent_rank_degree k hP N
  refine ⟨r,fun L => ?_⟩
  let K := (InvertibleSheaf.pullback i).obj L
  have hK : centralTwistEulerDelta k K.obj N = (r : ℤ) * K.eulerDegree k := hr K
  exact hK

private theorem component_degree_zero_of_not_curve (a : irreducibleComponents X)
    (h : topologicalKrullDim (originalReducedComponentIdeal X a).subscheme ≠ 1)
    (L : InvertibleSheaf X) : centralReducedComponentDegree k L a = 0 := by
  let P := originalReducedComponentIdeal X a
  let i := P.subschemeι
  let _ : P.subscheme.Over (Spec (CommRingCat.of k)) :=
    ⟨i ≫ X ↘ Spec (CommRingCat.of k)⟩
  let _ : IsProper (P.subscheme ↘ Spec (CommRingCat.of k)) :=
    inferInstanceAs (IsProper (i ≫ X ↘ Spec (CommRingCat.of k)))
  let _ : IsIntegral P.subscheme := isIntegral_subscheme_vanishingIdeal a.property.1
  have hP : topologicalKrullDim P.subscheme ≤ 1 :=
    i.isEmbedding.isInducing.topologicalKrullDim_le.trans hDim
  have hlt : topologicalKrullDim P.subscheme < 1 := lt_of_le_of_ne hP h
  have hzero : topologicalKrullDim P.subscheme = 0 :=
    le_antisymm (ENat.WithBot.lt_add_one_iff (m := 0).mp (by simpa using hlt))
      (TauCeti.topologicalKrullDim_nonneg_iff.mpr inferInstance)
  exact point_degree_zero k hzero ((InvertibleSheaf.pullback i).obj L)

private theorem list_effective_degree
    (cs : List (irreducibleComponents X × X.IdealSheafData)) :
    ∃ ds : List (irreducibleComponents X × ℕ),
      (∀ a ∈ ds, topologicalKrullDim (originalReducedComponentIdeal X a.1).subscheme = 1 ∧
        0 < a.2) ∧
      ∀ L : InvertibleSheaf X,
      (cs.map (centralRestrictedEulerTerm k L.obj)).sum =
        (ds.map (fun a => (a.2 : ℤ) * centralReducedComponentDegree k L a.1)).sum := by
  classical
  induction cs with
  | nil =>
    exact ⟨[],by simp,fun _ => rfl⟩
  | cons a cs ih =>
    obtain ⟨ds,hds,heq⟩ := ih
    obtain ⟨r,hr⟩ := component_term_rank k hDim a
    by_cases hc : topologicalKrullDim (originalReducedComponentIdeal X a.1).subscheme = 1
    · by_cases hz : r = 0
      · refine ⟨ds,hds,fun L => ?_⟩
        simp only [List.map_cons,List.sum_cons,hr L,hz,Nat.cast_zero,zero_mul,zero_add,heq L]
      · refine ⟨(a.1,r)::ds,?_,fun L => ?_⟩
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · exact ⟨hc,Nat.pos_of_ne_zero hz⟩
          · exact hds d hd
        · simp only [List.map_cons,List.sum_cons,hr L,heq L]
    · refine ⟨ds,hds,fun L => ?_⟩
      have hzero := component_degree_zero_of_not_curve k hDim a.1 hc L
      simp only [List.map_cons,List.sum_cons,hr L,hzero,mul_zero,zero_add,heq L]

/-- Actual effective one-cycle on the same proper central curve, with
degrees preserved for every actual line simultaneously. Every listed
curve is the reduced scheme of a genuine irreducible component of X;
point components and zero multiplicities have been omitted. -/
theorem actual_native_central_cycle_effective_degree :
    ∃ ds : List (irreducibleComponents X × ℕ),
      (∀ a ∈ ds, topologicalKrullDim (originalReducedComponentIdeal X a.1).subscheme = 1 ∧
        0 < a.2) ∧
      ∀ L : InvertibleSheaf X, L.eulerDegree k =
        (ds.map (fun a => (a.2 : ℤ) * centralReducedComponentDegree k L a.1)).sum := by
  obtain ⟨cs,hcs⟩ := actual_native_central_cycle_finite_devissage k hDim
  obtain ⟨ds,hds,heq⟩ := list_effective_degree k hDim cs
  exact ⟨ds,hds,fun L => (hcs L).trans (heq L)⟩

end
end BiranII.NativeCentralCycleEffectiveDegree
