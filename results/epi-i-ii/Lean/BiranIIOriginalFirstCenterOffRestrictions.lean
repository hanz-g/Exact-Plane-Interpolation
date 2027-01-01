import BiranIIOriginalAbsoluteFirstCenterOffOverlap

/-! Restriction of the original γᵢ along any smaller true base open. No new local model and no
cancellation of the blowup projection. -/
namespace BiranII.OriginalFirstCenterOffRestrictions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalAbsoluteFirstCenterCover
open BiranII.OriginalAbsoluteFirstCenterOffOverlap reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {Y : Scheme.{u}}
variable (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)
variable {ι : Type w} [Finite ι] (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ l, p l ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (i : ι)
variable (avoid : ∀ l, l ≠ i → Disjoint (Set.range v) (Set.range (p l)))
variable (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker)
variable (hp : Set.range (p i) ⊆ Set.range v)

local notation "Xb" => (pullback π (originalParameterProjection k))
local notation "Ob" => (originalFirstChartOffOverlap (v := v) (π := π) (hv := hv) (I := I))
local notation "Jb" => (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I))
local notation "Pb" => (Proj (grade Jb))
local notation "qb" => (Proj.toSpecCoeff (R := Polynomial A) (grade Jb))
local notation "jb" => (originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv))
local notation "gb" => (originalFirstChartOffLift (v := v) (π := π) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (i := i) (avoid := avoid) (hI := hI) (hp := hp))

/-- The same arrow into the actual marked Rees piece, restricted on the base. -/
def originalFirstOffRestriction
    (avoid : ∀ l, l ≠ i → Disjoint (Set.range v) (Set.range (p l)))
    (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker)
    (hp : Set.range (p i) ⊆ Set.range v)
    {T : (Xb).Opens} (h : T ≤ Ob) : T.toScheme ⟶ Pb := by
  let X : Scheme.{u} := Xb
  let O : X.Opens := Ob
  let P : Scheme.{u} := Pb
  let e : T.toScheme ⟶ O.toScheme := X.homOfLE h
  let g : O.toScheme ⟶ P :=
    originalFirstChartOffLift (v := v) (π := π) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (i := i) (avoid := avoid) (hI := hI) (hp := hp)
  exact e ≫ g

/-- Scheme-arrow pasting, before any Rees or affine chart can be unfolded. -/
private theorem off_square_through_mono {O P S X : Scheme.{u}}
    (g : O ⟶ P) (q : P ⟶ S) (j : S ⟶ X) [Mono j]
    (b : O ⟶ S) (c : O ⟶ X)
    (h : IsPullback (𝟙 O) g b q) (hc : g ≫ q ≫ j = c) :
    IsPullback g (𝟙 O) (q ≫ j) c := by
  have hq : g ≫ q = b := h.w.symm.trans (Category.id_comp _)
  have hbj : b ≫ j = c :=
    (congrArg (fun f : O ⟶ S => f ≫ j) hq.symm).trans ((Category.assoc g q j).trans hc)
  have hLow : IsPullback (𝟙 O) b c j :=
    IsPullback.of_horiz_isIso_mono ⟨(Category.id_comp _).trans hbj.symm⟩
  have hBoth : IsPullback g (𝟙 O ≫ 𝟙 O) (q ≫ j) c := h.flip.paste_vert hLow.flip
  simpa only [Category.id_comp] using hBoth

private theorem full_off_square_over_original_base :
    IsPullback gb (𝟙 (Ob).toScheme) (qb ≫ jb) (Ob).ι := by
  let X : Scheme.{u} := Xb
  let O : X.Opens := Ob
  let P : Scheme.{u} := Pb
  let S : Scheme.{u} := Spec (CommRingCat.of (Polynomial A))
  let j : S ⟶ X := jb
  let _ : IsOpenImmersion j :=
    actual_surface_affine_parameter_open_immersion (v := v) (π := π) (hv := hv)
  let V : S.Opens := j ⁻¹ᵁ (originalAbsoluteFirstCenterOffSupport (π := π) I)
  let σ : V.toScheme ≅ O.toScheme :=
    originalFirstChartOffBaseIso (v := v) (π := π) (hv := hv) (I := I)
  let b : O.toScheme ⟶ S := σ.inv ≫ V.ι
  let g : O.toScheme ⟶ P := gb
  let q : P ⟶ S := qb
  let c : O.toScheme ⟶ X := O.ι
  have hC : IsPullback (𝟙 O.toScheme) g b q :=
    actual_original_first_chart_off_lift_cartesian (v := v) (π := π) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (i := i) (avoid := avoid) (hI := hI) (hp := hp)
  have hOver : g ≫ q ≫ j = c :=
    actual_original_first_chart_off_lift_over_product (v := v) (π := π) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (i := i) (avoid := avoid) (hI := hI) (hp := hp)
  change IsPullback g (𝟙 O.toScheme) (q ≫ j) c
  exact off_square_through_mono g q j b c hC hOver

theorem actual_first_off_restriction_cartesian {T : (Xb).Opens} (h : T ≤ Ob) :
    IsPullback
      (originalFirstOffRestriction (v := v) (π := π) (hv := hv) (I := I)
        (p := p) (hbase := hbase) (i := i) (avoid := avoid) (hI := hI) (hp := hp) h)
      (𝟙 T.toScheme) (qb ≫ jb) T.ι := by
  have hC : IsPullback gb (𝟙 (Ob).toScheme) (qb ≫ jb) (Ob).ι :=
    full_off_square_over_original_base (v := v) (π := π) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (i := i) (avoid := avoid) (hI := hI) (hp := hp)
  have hP : IsPullback ((Xb).homOfLE h ≫ gb) (𝟙 T.toScheme) (qb ≫ jb)
      ((Xb).homOfLE h ≫ (Ob).ι) := (IsPullback.id_vert ((Xb).homOfLE h)).paste_horiz hC
  rw [Scheme.homOfLE_ι] at hP
  exact hP

theorem actual_first_off_restriction_over_product {T : (Xb).Opens} (h : T ≤ Ob) :
    (originalFirstOffRestriction (v := v) (π := π) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (i := i) (avoid := avoid) (hI := hI) (hp := hp) h) ≫
      (qb ≫ jb) = T.ι := by
  have hP := actual_first_off_restriction_cartesian (v := v) (π := π) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (i := i) (avoid := avoid) (hI := hI) (hp := hp) h
  exact hP.w.trans (Category.id_comp _)

/-- All further restrictions reuse the fixed γᵢ, including triple overlaps. -/
theorem actual_first_off_restriction_comp {T S : (Xb).Opens} (hTS : T ≤ S) (hS : S ≤ Ob) :
    (Xb).homOfLE hTS ≫ (originalFirstOffRestriction (v := v) (π := π) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (i := i) (avoid := avoid) (hI := hI) (hp := hp) hS) =
    originalFirstOffRestriction (v := v) (π := π) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (i := i) (avoid := avoid) (hI := hI) (hp := hp) (hTS.trans hS) := by
  change (Xb).homOfLE hTS ≫ (Xb).homOfLE hS ≫ gb =
    (Xb).homOfLE (hTS.trans hS) ≫ gb
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun a : T.toScheme ⟶ (Ob).toScheme => a ≫ gb) ((Xb).homOfLE_homOfLE hTS hS))

end
end BiranII.OriginalFirstCenterOffRestrictions
