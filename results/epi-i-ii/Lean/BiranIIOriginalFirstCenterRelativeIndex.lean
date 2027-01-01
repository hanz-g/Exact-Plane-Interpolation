import BiranIIOriginalAbsoluteFirstCenterCover
import Mathlib.AlgebraicGeometry.RelativeGluing

namespace BiranII.OriginalFirstCenterRelativeIndex
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterAffineRange BiranII.OriginalAbsoluteFirstCenterCover
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

/-- Retain distinct marked tags, even if two corresponding opens are empty. -/
structure FirstCenterTag {X : Scheme.{u}} {ι : Type w}
    (U : ι → X.Opens) (W : X.Opens) : Type (max u w) where
  tag : ι ⊕ {T : X.Opens // T ≤ W}

namespace FirstCenterTag
variable {X : Scheme.{u}} {ι : Type w} {U : ι → X.Opens} {W : X.Opens}

def marked (i : ι) : FirstCenterTag U W := ⟨Sum.inl i⟩

def off (T : X.Opens) (hT : T ≤ W) : FirstCenterTag U W := ⟨Sum.inr ⟨T, hT⟩⟩

def baseOpen (a : FirstCenterTag U W) : X.Opens :=
  match a.tag with
  | Sum.inl i => U i
  | Sum.inr T => T.val

private def tagLE (a b : FirstCenterTag U W) : Prop :=
  match a.tag, b.tag with
  | Sum.inl i, Sum.inl j => i = j
  | Sum.inl _, Sum.inr _ => False
  | Sum.inr T, Sum.inl j => T.val ≤ U j
  | Sum.inr T, Sum.inr S => T.val ≤ S.val

instance : Preorder (FirstCenterTag U W) where
  le := tagLE
  le_refl := by
    rintro ⟨i | T⟩
    · exact (rfl : i = i)
    · exact (le_rfl : T.val ≤ T.val)
  le_trans := by
    rintro ⟨i | R⟩ ⟨j | S⟩ ⟨l | T⟩ h g
    · exact (show i = j from h).trans (show j = l from g)
    · exact (show False from g).elim
    · exact (show False from h).elim
    · exact (show False from h).elim
    · have e : j = l := g
      subst l
      exact h
    · exact (show False from g).elim
    · exact (show R.val ≤ S.val from h).trans (show S.val ≤ U l from g)
    · exact (show R.val ≤ S.val from h).trans (show S.val ≤ T.val from g)

theorem baseOpen_mono : Monotone (baseOpen (U := U) (W := W)) := by
  rintro ⟨i | T⟩ ⟨j | S⟩ h
  · have hij : i = j := h
    subst j
    exact le_rfl
  · exact (show False from h).elim
  · exact h
  · exact h

instance [Finite ι] : Small.{u} (FirstCenterTag U W) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let e : FirstCenterTag U W ≃ (ι ⊕ {T : X.Opens // T ≤ W}) :=
    ⟨FirstCenterTag.tag, FirstCenterTag.mk, by
      intro x
      cases x
      rfl, fun _ => rfl⟩
  exact Small.mk' (e.trans (Equiv.sumCongr (Fintype.equivFin ι)
    (Equiv.refl {T : X.Opens // T ≤ W})))

theorem common_refinement
    (hsep : ∀ i j : ι, i ≠ j → U i ⊓ U j ≤ W) (a b : FirstCenterTag U W) :
    ∃ c : FirstCenterTag U W, c ≤ a ∧ c ≤ b ∧ c.baseOpen = a.baseOpen ⊓ b.baseOpen := by
  classical
  rcases a with ⟨i | R⟩ <;> rcases b with ⟨j | S⟩
  · by_cases hij : i = j
    · subst j
      have hr : marked (U := U) (W := W) i ≤ marked i := le_rfl
      exact ⟨marked i, hr, hr, (inf_idem (U i)).symm⟩
    · exact ⟨off (U i ⊓ U j) (hsep i j hij), (by change U i ⊓ U j ≤ U i; exact inf_le_left), (by change U i ⊓ U j ≤ U j; exact inf_le_right), rfl⟩
  · exact ⟨off (U i ⊓ S.val) (inf_le_right.trans S.property),
      (by change U i ⊓ S.val ≤ U i; exact inf_le_left), (by change U i ⊓ S.val ≤ S.val; exact inf_le_right), rfl⟩
  · exact ⟨off (R.val ⊓ U j) (inf_le_left.trans R.property),
      (by change R.val ⊓ U j ≤ R.val; exact inf_le_left), (by change R.val ⊓ U j ≤ U j; exact inf_le_right), rfl⟩
  · exact ⟨off (R.val ⊓ S.val) (inf_le_left.trans R.property),
      (by change R.val ⊓ S.val ≤ R.val; exact inf_le_left), (by change R.val ⊓ S.val ≤ S.val; exact inf_le_right), rfl⟩

end FirstCenterTag

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w}
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

abbrev ActualFirstGlueTag :=
  FirstCenterTag
    (fun (i : ι) => Subtype.val (originalFirstCenterAffineRange (v := v i) (π := π) (hv := hv i)))
    (originalAbsoluteFirstCenterOffSupport (π := π) I)

theorem actual_first_glue_tag_refines_intersection [Finite ι]
    (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
    (avoid : ∀ i j, j ≠ i → Disjoint (Set.range (v i)) (Set.range (p j)))
    (a b : ActualFirstGlueTag (π := π) (A := A) (v := v) (hv := hv) (I := I)) :
    ∃ c : ActualFirstGlueTag (π := π) (A := A) (v := v) (hv := hv) (I := I),
      c ≤ a ∧ c ≤ b ∧ c.baseOpen = a.baseOpen ⊓ b.baseOpen :=
  FirstCenterTag.common_refinement (fun i j hij => by
    let _ : Nonempty ι := ⟨i⟩
    exact actual_distinct_first_center_ranges_meet_off_support
      (π := π) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) i j hij) a b

end
end BiranII.OriginalFirstCenterRelativeIndex
