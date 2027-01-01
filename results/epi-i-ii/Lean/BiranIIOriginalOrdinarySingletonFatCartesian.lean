import BiranIIOriginalOrdinarySingletonGlobalFrame
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import EPIActualNativeTopSquareModuleSection

/-! The actual ordinary singleton, on the chosen separator and its original
Cartesian lift into the first plane blowup, carries **all** of its thick
closed subschemes unchanged. The result also gives the actual pullback
square on sections, not a comparison after choosing another line frame.
The original proper weighted ideal is the unit ideal on that same fat
subscheme. This is the off-centre step needed before adjoining the
moving ordinary jet to the original fixed near system. -/
namespace BiranII.OriginalOrdinarySingletonFatCartesian
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules Scheme.IdealSheafData TopologicalSpace
open EPIOneMarkedRees EPI.Incidence.Coble.PlaneBlowup
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIPaperI.OriginalX0MarkedPointNativeReadback
open EPI.ActualNativePullbackSections EPI.ActualNativePulledFrameUnit
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.NativeGlobalSelectedDirectionSectionRank
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalOrdinarySingletonOffCenter
open BiranII.OriginalOrdinarySingletonGlobalFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k] {ι : Type w} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The canonical section identity on a rigid actual square. Its
proposition is named only to avoid unfolding the original two fat
closed subschemes while elaborating the composition of three
pullback module isomorphisms. -/
def OrdinaryFatCanonicalSectionSquare {P Y Z W : Scheme.{u}}
    (β : Y ⟶ P) (i : Z ⟶ Y) (a : Z ⟶ W) (j : W ⟶ P)
    (h : i ≫ β = a ≫ j) : Prop :=
  ∀ (D : P.Modules) (s : Γ(D,⊤)),
    let T : W.Modules := (Scheme.Modules.pullback j).obj D
    let C := actualNativeTopSquareModuleIso β i a j h D T (Iso.refl T)
    C.hom.app ⊤
      (actualNativePullSection i ((Scheme.Modules.pullback β).obj D) ⊤
        (actualNativePullSection β D ⊤ s)) =
    actualNativePullSection a T ⊤ (actualNativePullSection j D ⊤ s)

private theorem canonical_section_square {P Y Z W : Scheme.{u}}
    (β : Y ⟶ P) (i : Z ⟶ Y) (a : Z ⟶ W) (j : W ⟶ P)
    (h : i ≫ β = a ≫ j) : OrdinaryFatCanonicalSectionSquare β i a j h := by
  intro D s T C
  exact actual_native_top_square_module_iso_section β i a j h D T (Iso.refl T) s
    (actualNativePullSection j D ⊤ s) rfl

theorem actual_original_ordinary_singleton_fat_cartesian
    (p : ι → k × k) (a : k)
    (hs : MvPolynomial.eval (markCoordinate (a,0)) (ordinarySingletonSeparator p) ≠ 0)
    (v : Spec (CommRingCat.of (ordinarySingletonRing p a)) ⟶
      (originalFiniteProjectiveCenter p).blowup)
    (hPB : IsPullback (𝟙 (Spec (CommRingCat.of (ordinarySingletonRing p a)))) v
      (ordinarySingletonPlaneChart p a) (originalFiniteProjectiveCenter p).blowupToBase)
    (hv : v ≫ (originalFiniteProjectiveCenter p).blowupToBase = ordinarySingletonPlaneChart p a)
    (t : k) (n : ℕ) :
    let β := (originalFiniteProjectiveCenter p).blowupToBase
    let m := originalOrdinarySingletonMark p a hs v t
    let g := originalPointX₀ a t
    let J := g.ker ^ n
    let K := m.ker ^ n
    m ≫ β = g ∧ IsPullback m (𝟙 (Spec (CommRingCat.of k))) β g ∧
    K = J.comap β ∧
    ∃ (e : K.subscheme ≅ J.subscheme)
        (he : K.subschemeι ≫ β = e.hom ≫ J.subschemeι),
      IsPullback K.subschemeι e.hom β J.subschemeι ∧
      (∀ nV : ι → ℕ, (originalFiniteProjectiveExceptionalWeight p nV).comap K.subschemeι = ⊤) ∧
      OrdinaryFatCanonicalSectionSquare β K.subschemeι e.hom J.subschemeι he := by
  intro β m g J K
  let f := ordinarySingletonPlaneChart p a
  let S := Spec (CommRingCat.of (ordinarySingletonRing p a))
  let r : Spec (CommRingCat.of k) ⟶ S :=
    Spec.map (CommRingCat.ofHom (nativeRankChartResidue (a,0) 0
      (ordinarySingletonSeparator p) hs t))
  have hm : m ≫ β = g :=
    ((actual_original_ordinary_singleton_mark_geometry p a hs v hv).1 t).1
  have hr : r ≫ f = g := by
    calc
      r ≫ f = r ≫ (v ≫ β) := congrArg (fun b => r ≫ b) hv.symm
      _ = (r ≫ v) ≫ β := (Category.assoc _ _ _).symm
      _ = g := hm
  have h0 : IsPullback (𝟙 (Spec (CommRingCat.of k))) r r (𝟙 S) :=
    IsPullback.of_horiz_isIso ⟨by simp only [Category.id_comp,Category.comp_id]⟩
  have hmPB : IsPullback m (𝟙 (Spec (CommRingCat.of k))) β g := by
    have h := (h0.paste_vert hPB).flip
    rw [hr] at h
    exact h
  let _ : IsClosedImmersion g := originalPointX₀_isClosedImmersion a t
  have hker : m.ker = g.ker.comap β := ker_eq_comap_of_isPullback g hmPB
  have hK : K = J.comap β :=
    (congrArg (fun L : (originalFiniteProjectiveCenter p).blowup.IdealSheafData => L ^ n) hker).trans
      (comap_pow g.ker β n).symm
  let _ : IsOpenImmersion f := actual_original_ordinary_singleton_plane_chart_open p a
  have hClosed : (g.ker.support : Set (originalPlane k)) = Set.range g :=
    g.support_ker.trans g.isClosedEmbedding.isClosed_range.closure_eq
  have hRangeG : Set.range g ⊆ Set.range f := by
    rintro _ ⟨z,rfl⟩
    exact ⟨r z,(Scheme.Hom.comp_apply r f z).symm.trans
      (congrArg (fun b : Spec (CommRingCat.of k) ⟶ originalPlane k => b z) hr)⟩
  have hRange : Set.range J.subschemeι ⊆ Set.range f := by
    rw [J.range_subschemeι]
    intro x hx
    by_cases hn : n = 0
    · have hJ : J.support = ⊥ := by
        change (g.ker ^ n).support = ⊥
        calc
          _ = ((1 : (originalPlane k).IdealSheafData)).support :=
            congrArg (fun L : (originalPlane k).IdealSheafData => L.support)
              ((congrArg (fun d : ℕ => g.ker ^ d) hn).trans (pow_zero _))
          _ = ⊥ := rfl
      rw [hJ] at hx
      exact False.elim hx
    · have hJ : J.support = g.ker.support := support_pow g.ker n hn
      have hg : x ∈ (g.ker.support : Set (originalPlane k)) := by
        rw [hJ] at hx
        exact hx
      apply hRangeG
      rw [← hClosed]
      exact hg
  let q : J.subscheme ⟶ S := IsOpenImmersion.lift f J.subschemeι hRange
  have hq : q ≫ f = J.subschemeι := IsOpenImmersion.lift_fac _ _ _
  let l := q ≫ v
  have hqPB : IsPullback (𝟙 J.subscheme) q q (𝟙 S) :=
    IsPullback.of_horiz_isIso ⟨by simp only [Category.id_comp,Category.comp_id]⟩
  have hFat : IsPullback l (𝟙 J.subscheme) β J.subschemeι := by
    have h := (hqPB.paste_vert hPB).flip
    rw [hq] at h
    exact h
  have hl : l ≫ β = J.subschemeι := hFat.w.trans (Category.id_comp _)
  let _ : IsClosedImmersion l :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hFat.flip inferInstance
  have hL : l.ker = K :=
    (ker_eq_comap_of_isPullback J.subschemeι hFat).trans
      ((congrArg (fun L : (originalPlane k).IdealSheafData => L.comap β)
        (ker_subschemeι J)).trans hK.symm)
  have hEq : K.subschemeι.ker = l.ker := (ker_subschemeι K).trans hL.symm
  let e₀ : K.subscheme ⟶ J.subscheme :=
    IsClosedImmersion.lift l K.subschemeι hEq.ge
  have he₀ : e₀ ≫ l = K.subschemeι := IsClosedImmersion.lift_fac _ _ _
  let _ : IsIso e₀ := IsClosedImmersion.isIso_of_ker_eq K.subschemeι l e₀ he₀ hEq
  let e : K.subscheme ≅ J.subscheme := asIso e₀
  have he : K.subschemeι ≫ β = e.hom ≫ J.subschemeι := by
    calc
      _ = (e.hom ≫ l) ≫ β := congrArg (fun j => j ≫ β) he₀.symm
      _ = e.hom ≫ (l ≫ β) := Category.assoc _ _ _
      _ = _ := congrArg (fun j => e.hom ≫ j) hl
  have hPull : IsPullback K.subschemeι e.hom β J.subschemeι :=
    hFat.of_iso' e (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (he₀.trans (Category.comp_id _).symm) (Category.comp_id _)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  refine ⟨hm,hmPB,hK,e,he,hPull,?_,?_⟩
  · intro nV
    let W := originalFiniteProjectiveWeight p nV
    have hTop : W.comap f = ⊤ :=
      actual_original_ordinary_singleton_plane_chart_weights_top p a nV
    have hW : W.comap J.subschemeι = ⊤ := by
      calc
        _ = W.comap (q ≫ f) := congrArg (fun b => W.comap b) hq.symm
        _ = (W.comap f).comap q := comap_comp W q f
        _ = ⊤ := by
          rw [hTop,comap_top]
    change (W.comap β).comap K.subschemeι = ⊤
    calc
      _ = W.comap (K.subschemeι ≫ β) := (comap_comp _ _ _).symm
      _ = W.comap (e.hom ≫ J.subschemeι) := congrArg (fun b => W.comap b) he
      _ = (W.comap J.subschemeι).comap e.hom := comap_comp W _ _
      _ = ⊤ := by rw [hW,comap_top]
  · exact canonical_section_square β K.subschemeι e.hom J.subschemeι he

end
end BiranII.OriginalOrdinarySingletonFatCartesian
