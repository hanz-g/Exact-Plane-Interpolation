import EPIPaperICriticalActualRelativeReesChart
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Equality

/-! Two restrictions of the same original Rees morphism pick out the
actual reciprocal chart ratios. The computation is on the true
degree-two overlap with the two real homogeneous localization maps. -/
namespace EPIPaperI.CriticalOriginalRelativeActualReesRatioReciprocal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

abbrev originalSpecTopReadback {B : CommRingCat.{u}} {X : Scheme.{u}} (j : X ⟶ Spec B) :
    B ⟶ Γ(X, ⊤) :=
  (Scheme.ΓSpecIso B).inv ≫ j.appTop

theorem original_spec_top_readback_factor {B C : CommRingCat.{u}} {X : Scheme.{u}}
    (f : B ⟶ C) (g : X ⟶ Spec C) (j : X ⟶ Spec B) (h : g ≫ Spec.map f = j) :
    originalSpecTopReadback j = f ≫ originalSpecTopReadback g := by
  subst j
  change (Scheme.ΓSpecIso B).inv ≫ (g ≫ Spec.map f).appTop =
    f ≫ ((Scheme.ΓSpecIso C).inv ≫ g.appTop)
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]

theorem original_chart_ratios_mul_eq_one_of_same_Proj (p : Marks k) (i : Fin 10) (a b : Fin 2)
    {X : Scheme.{u}}
    (l : X ⟶ Spec (CommRingCat.of (Chart p i a)))
    (r : X ⟶ Spec (CommRingCat.of (Chart p i b)))
    (h : l ≫ inclusion p i a = r ≫ inclusion p i b) :
    (originalSpecTopReadback l).hom (ratio p i a b) *
      (originalSpecTopReadback r).hom (ratio p i b a) = 1 := by
  let G := reesAlgebra.grade (center p)
  let f := degreeOne p i a
  let g := degreeOne p i b
  let hf : f ∈ G 1 := degreeOne_mem p i a
  let hg : g ∈ G 1 := degreeOne_mem p i b
  let B := CommRingCat.of (Away G (f * g))
  let φ : CommRingCat.of (Chart p i a) ⟶ B :=
    CommRingCat.ofHom (awayMap G hg (rfl : f * g = f * g))
  let ψ : CommRingCat.of (Chart p i b) ⟶ B :=
    CommRingCat.ofHom (awayMap G hf (mul_comm f g))
  let e : pullback (inclusion p i a) (inclusion p i b) ≅ Spec B :=
    Proj.pullbackAwayιIso G hf Nat.one_pos hg Nat.one_pos rfl
  let w : X ⟶ Spec B := pullback.lift l r h ≫ e.hom
  have hl : w ≫ Spec.map φ = l := by
    have he : e.hom ≫ Spec.map φ = pullback.fst (inclusion p i a) (inclusion p i b) :=
      Proj.pullbackAwayιIso_hom_SpecMap_awayMap_left G hf Nat.one_pos hg Nat.one_pos rfl
    change (pullback.lift l r h ≫ e.hom) ≫ Spec.map φ = l
    rw [Category.assoc, he, pullback.lift_fst]
  have hr : w ≫ Spec.map ψ = r := by
    have he : e.hom ≫ Spec.map ψ = pullback.snd (inclusion p i a) (inclusion p i b) :=
      Proj.pullbackAwayιIso_hom_SpecMap_awayMap_right G hf Nat.one_pos hg Nat.one_pos rfl
    change (pullback.lift l r h ≫ e.hom) ≫ Spec.map ψ = r
    rw [Category.assoc, he, pullback.lift_snd]
  have hn : g ∈ G (1 • (1 : ℕ)) := by simpa only [one_nsmul] using hg
  have hrr : ψ.hom (ratio p i b b) = φ.hom (ratio p i a b) * ψ.hom (ratio p i b a) :=
    HomogeneousLocalization.awayMap_mk_one_eq_mul G hf hg hn
  have hone : ratio p i b b = 1 := HomogeneousLocalization.Away.mk_self hg hn
  have hlv : (originalSpecTopReadback l).hom (ratio p i a b) =
      (originalSpecTopReadback w).hom (φ.hom (ratio p i a b)) :=
    congrArg (fun t : CommRingCat.of (Chart p i a) ⟶ Γ(X, ⊤) => t.hom (ratio p i a b))
      (original_spec_top_readback_factor φ w l hl)
  have hrv : (originalSpecTopReadback r).hom (ratio p i b a) =
      (originalSpecTopReadback w).hom (ψ.hom (ratio p i b a)) :=
    congrArg (fun t : CommRingCat.of (Chart p i b) ⟶ Γ(X, ⊤) => t.hom (ratio p i b a))
      (original_spec_top_readback_factor ψ w r hr)
  rw [hlv, hrv, ← map_mul, ← hrr, hone, map_one, map_one]

end
end EPIPaperI.CriticalOriginalRelativeActualReesRatioReciprocal
