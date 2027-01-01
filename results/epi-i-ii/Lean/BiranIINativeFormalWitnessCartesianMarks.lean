import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Read the actual formal witness from its two original pullback
projections and its labelled disjoint support, without choosing another
field fibre or another set of marks. -/
namespace BiranII.NativeFormalWitnessCartesianMarks
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
theorem actual_native_formal_witness_cartesian_marks
    {k F : Type u} [Field k] [Field F] [Algebra k F]
    {Y T : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k))
    (g : T ⟶ Y) (r : T ⟶ Spec (CommRingCat.of F))
    (e : T ≅ pullback π (Spec.map (CommRingCat.ofHom (algebraMap k F))))
    (hg : e.hom ≫ pullback.fst π (Spec.map (CommRingCat.ofHom (algebraMap k F))) = g)
    (hr : e.hom ≫ pullback.snd π (Spec.map (CommRingCat.ofHom (algebraMap k F))) = r)
    {I : Type v} (m : I → (Spec (CommRingCat.of F) ⟶ T))
    (hd : Pairwise (fun i j => Disjoint (((m i).ker).support : Set ↥T)
      (((m j).ker).support : Set ↥T))) (s : Finset I) :
    IsPullback g r π (Spec.map (CommRingCat.ofHom (algebraMap k F))) ∧
      Function.Injective (fun a : s => m a.val) := by
  have hc : g ≫ π = r ≫ Spec.map (CommRingCat.ofHom (algebraMap k F)) := by
    calc
      _ = (e.hom ≫ pullback.fst π (Spec.map (CommRingCat.ofHom (algebraMap k F)))) ≫ π :=
        congrArg (· ≫ π) hg.symm
      _ = e.hom ≫ (pullback.fst π (Spec.map (CommRingCat.ofHom (algebraMap k F))) ≫ π) :=
        Category.assoc _ _ _
      _ = e.hom ≫ (pullback.snd π (Spec.map (CommRingCat.ofHom (algebraMap k F))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k F))) :=
          congrArg (e.hom ≫ ·) pullback.condition
      _ = (e.hom ≫ pullback.snd π (Spec.map (CommRingCat.ofHom (algebraMap k F)))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k F)) := (Category.assoc _ _ _).symm
      _ = _ := congrArg (· ≫ Spec.map (CommRingCat.ofHom (algebraMap k F))) hr
  refine ⟨IsPullback.of_iso_pullback ⟨hc⟩ e hg hr,?_⟩
  intro a b hab
  change m a.val = m b.val at hab
  apply Subtype.ext
  by_contra hn
  let x : Spec (CommRingCat.of F) := (⊥ : PrimeSpectrum F)
  have ha : m a.val x ∈ (((m a.val).ker).support : Set ↥T) :=
    (m a.val).range_subset_ker_support (Set.mem_range_self x)
  have hb' : m b.val x ∈ (((m b.val).ker).support : Set ↥T) :=
    (m b.val).range_subset_ker_support (Set.mem_range_self x)
  have hEq : m a.val x = m b.val x :=
    congrArg (fun f : Spec (CommRingCat.of F) ⟶ T => f x) hab
  have hb : m a.val x ∈ (((m b.val).ker).support : Set ↥T) :=
    Eq.mpr (congrArg (fun z : ↥T => z ∈ (((m b.val).ker).support : Set ↥T)) hEq) hb'
  exact Set.disjoint_left.mp (hd hn) ha hb
end
end BiranII.NativeFormalWitnessCartesianMarks
