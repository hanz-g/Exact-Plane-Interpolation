import BiranIIOriginalFirstCenterRelativeIndex
import BiranIIOriginalFirstCenterOffRestrictions

namespace BiranII.OriginalFirstCenterRelativeSourceDiagram
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalAbsoluteFirstCenterOffOverlap
open BiranII.OriginalFirstCenterOffRestrictions BiranII.OriginalFirstCenterRelativeIndex reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w}
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "Xb" => (pullback π (originalParameterProjection k))
local notation "Ub" => (fun (i : ι) => Subtype.val (originalFirstCenterAffineRange
  (v := v i) (π := π) (hv := hv i)))
local notation "Tb" => (ActualFirstGlueTag (π := π) (A := A) (v := v) (hv := hv) (I := I))
local notation "Pb" i:arg => (Proj (grade (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))))

def originalFirstReesPiece (a : Tb) : Scheme.{u} :=
  match a.tag with
  | Sum.inl i => Pb i
  | Sum.inr T => T.val.toScheme

def originalFirstReesTransition [Finite ι]
    (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
    (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
    (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))
    {a b : Tb} (f : a ⟶ b) :
    originalFirstReesPiece (π := π) (A := A) (v := v) (hv := hv) (I := I) a ⟶ originalFirstReesPiece (π := π) (A := A) (v := v) (hv := hv) (I := I) b := by
  rcases a with ⟨i | R⟩ <;> rcases b with ⟨j | S⟩
  · have e : i = j := f.le
    exact eqToHom (congrArg (fun (l : ι) => Pb l) e)
  · exact (show False from f.le).elim
  · exact originalFirstOffRestriction (v := v j) (π := π) (hv := hv j) (I := I)
      (p := p) (hbase := hbase) (i := j) (avoid := avoid j) (hI := hI) (hp := owns j)
      (le_inf (show R.val ≤ Ub j from f.le) R.property)
  · exact (Xb).homOfLE (show R.val ≤ S.val from f.le)

variable [Finite ι]
variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))
local notation "ma" => (originalFirstReesTransition (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "pc" => (originalFirstReesPiece (π := π) (A := A) (v := v) (hv := hv) (I := I))

private theorem reesTransition_id (a : Tb) : ma (𝟙 a) = 𝟙 (pc a) := by
  rcases a with ⟨i | R⟩
  · rfl
  · exact (Xb).homOfLE_rfl R.val

private theorem reesTransition_comp {a b c : Tb} (f : a ⟶ b) (g : b ⟶ c) :
    ma (f ≫ g) = ma f ≫ ma g := by
  rcases a with ⟨i | R⟩ <;> rcases b with ⟨j | S⟩ <;> rcases c with ⟨l | T⟩
  · have h₁ : i = j := f.le
    subst j
    have h₂ : i = l := g.le
    subst l
    have ef : f = 𝟙 _ := Subsingleton.elim _ _
    have eg : g = 𝟙 _ := Subsingleton.elim _ _
    rw [ef, eg]
    simp only [Category.id_comp, reesTransition_id]
  · exact (show False from g.le).elim
  · exact (show False from f.le).elim
  · exact (show False from f.le).elim
  · have hl : j = l := g.le
    subst l
    have eg : g = 𝟙 _ := Subsingleton.elim _ _
    rw [eg]
    simp only [Category.comp_id, reesTransition_id]
  · exact (show False from g.le).elim
  · let e : R.val ≤ S.val := f.le
    let h : S.val ≤ (originalFirstChartOffOverlap (v := v l) (π := π) (hv := hv l) (I := I)) :=
      le_inf (show S.val ≤ Ub l from g.le) S.property
    exact (actual_first_off_restriction_comp (v := v l) (π := π) (hv := hv l) (I := I)
      (p := p) (hbase := hbase) (i := l) (avoid := avoid l) (hI := hI) (hp := owns l) e h).symm
  · exact ((Xb).homOfLE_homOfLE (show R.val ≤ S.val from f.le)
      (show S.val ≤ T.val from g.le)).symm

/-- The source diagram: the actual physical Rees Proj on marked tags, and
the identity scheme over each open off the true center. -/
def originalFirstReesDiagram : Tb ⥤ Scheme.{u} where
  obj := pc
  map := ma
  map_id a := reesTransition_id (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) a
  map_comp f g := reesTransition_comp (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) f g

end
end BiranII.OriginalFirstCenterRelativeSourceDiagram
