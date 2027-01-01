import BiranIINativeSchemeIsoPullbackCohomology
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-! Exact actual nested/composite Cartesian comparison of the SAME
formal line: the original two-stage pullback relative to l and
the pullback of the composite family have the same structural
arrow and line, and hence the same cohomology in every degree. -/
namespace BiranII.NativeFormalNestedCompositeCohomology
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeSchemeIsoPullbackCohomology
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_formal_nested_composite_cohomology
    (L : Type u) [CommRing L] {G Y E : Scheme.{u}}
    (b : G ⟶ Y) (p : Y ⟶ E) (l : Spec (CommRingCat.of L) ⟶ E)
    (M : G.Modules) :
    let _T := pullback p l
    let f := pullback.fst p l
    let F := pullback b f
    let j := pullback.fst b f
    let rF := pullback.snd b f ≫ pullback.snd p l
    let X := pullback (b ≫ p) l
    let jA := pullback.fst (b ≫ p) l
    let rA := pullback.snd (b ≫ p) l
    let MF := (Scheme.Modules.pullback j).obj M
    let MA := (Scheme.Modules.pullback jA).obj M
    let _ : F.Over (Spec (CommRingCat.of L)) := ⟨rF⟩
    let _ : X.Over (Spec (CommRingCat.of L)) := ⟨rA⟩
    ∃ e : F ≅ X,
      e.hom ≫ jA = j ∧ e.hom ≫ rA = rF ∧
      Nonempty (MF ≅ (Scheme.Modules.pullback e.hom).obj MA) ∧
      ∀ n : ℕ, Nonempty (Cohomology MF n ≃ₗ[L] Cohomology MA n) := by
  intro T f F j rF X jA rA MF MA overF overX
  let _ : F.Over (Spec (CommRingCat.of L)) := overF
  let _ : X.Over (Spec (CommRingCat.of L)) := overX
  have H : IsPullback j rF (b ≫ p) l :=
    (IsPullback.of_hasPullback b f).paste_vert (IsPullback.of_hasPullback p l)
  let e : F ≅ X := H.isoPullback
  have hj : e.hom ≫ jA = j := H.isoPullback_hom_fst
  have hr : e.hom ≫ rA = rF := H.isoPullback_hom_snd
  let _ : e.hom.IsOver (Spec (CommRingCat.of L)) := ⟨hr⟩
  let eM : MF ≅ (Scheme.Modules.pullback e.hom).obj MA :=
    (Scheme.Modules.pullbackCongr hj.symm).app M ≪≫
      ((Scheme.Modules.pullbackComp e.hom jA).app M).symm
  exact ⟨e,hj,hr,⟨eM⟩,fun n =>
    ⟨nativeSchemeIsoPullbackCohomologyEquiv L e MA MF eM n⟩⟩

theorem actual_native_formal_nested_composite_cohomology_finite_iff
    (L : Type u) [CommRing L] {G Y E : Scheme.{u}}
    (b : G ⟶ Y) (p : Y ⟶ E) (l : Spec (CommRingCat.of L) ⟶ E)
    (M : G.Modules) :
    let _T := pullback p l
    let f := pullback.fst p l
    let F := pullback b f
    let j := pullback.fst b f
    let rF := pullback.snd b f ≫ pullback.snd p l
    let X := pullback (b ≫ p) l
    let jA := pullback.fst (b ≫ p) l
    let rA := pullback.snd (b ≫ p) l
    let MF := (Scheme.Modules.pullback j).obj M
    let MA := (Scheme.Modules.pullback jA).obj M
    let _ : F.Over (Spec (CommRingCat.of L)) := ⟨rF⟩
    let _ : X.Over (Spec (CommRingCat.of L)) := ⟨rA⟩
    ∀ n : ℕ, Module.Finite L (Cohomology MF n) ↔
      Module.Finite L (Cohomology MA n) := by
  intro T f F j rF X jA rA MF MA overF overX n
  let _ : F.Over (Spec (CommRingCat.of L)) := overF
  let _ : X.Over (Spec (CommRingCat.of L)) := overX
  obtain ⟨_,_,_,_,hC⟩ := actual_native_formal_nested_composite_cohomology L b p l M
  let eH : Cohomology MF n ≃ₗ[L] Cohomology MA n := (hC n).some
  constructor
  · intro h
    let _ : Module.Finite L (Cohomology MF n) := h
    exact Module.Finite.equiv eH
  · intro h
    let _ : Module.Finite L (Cohomology MA n) := h
    exact Module.Finite.equiv eH.symm

end
end BiranII.NativeFormalNestedCompositeCohomology
