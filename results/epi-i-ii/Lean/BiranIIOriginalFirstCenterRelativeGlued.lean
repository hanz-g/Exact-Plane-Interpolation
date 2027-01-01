import BiranIIOriginalFirstCenterRelativeBase
import BiranIIOriginalFirstCenterRelativeMixedSquare
import BiranIIOriginalFirstCenterRelativeSourceDiagram

/-! Gluing the physical Rees charts over the original product.
No identification with an independently named Tau global blowup is asserted. -/
namespace BiranII.OriginalFirstCenterRelativeGlued
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterOffRestrictions
open BiranII.OriginalFirstCenterRelativeIndex BiranII.OriginalFirstCenterRelativeBase
open BiranII.OriginalFirstCenterRelativeMixedSquare
open BiranII.OriginalFirstCenterRelativeSourceDiagram reesAlgebra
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
local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "Ub" => (fun (i : ι) => Subtype.val (originalFirstCenterAffineRange
  (v := v i) (π := π) (hv := hv i)))
local notation "Tb" => (ActualFirstGlueTag (π := π) (A := A) (v := v) (hv := hv) (I := I))
local notation "qb" i:arg => (Proj.toSpecCoeff (R := Polynomial (A i))
  (grade (originalFirstCenterChartIdeal (v := v i) (π := π) (hv := hv i) (I := I))))

def originalFirstReesComponent (a : Tb) :
    originalFirstReesPiece (π := π) (A := A) (v := v) (hv := hv) (I := I) a ⟶ a.baseOpen.toScheme :=
  match a with
  | ⟨Sum.inl i⟩ => qb i ≫ originalFirstChartBaseFactor (v := v i) (π := π) (hv := hv i)
  | ⟨Sum.inr T⟩ => 𝟙 T.val.toScheme

variable [Finite ι]
variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Cb" => (originalFirstGlueCover (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (owns := owns))
local notation "Db" => (originalFirstGlueCoverDirected (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (owns := owns) (avoid := avoid))
local notation "Fb" => (originalFirstReesDiagram (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "pb" => (originalFirstReesComponent (π := π) (A := A) (v := v) (hv := hv) (I := I))
local notation "bb" => (originalFirstGlueBaseTransition (π := π) (A := A) (v := v) (hv := hv) (I := I))

private theorem original_first_rees_projection_local {a b : Tb} (f : a ⟶ b) :
    IsPullback ((Fb).map f) (pb a) (pb b) (bb f) := by
  rcases a with ⟨i | R⟩ <;> rcases b with ⟨j | S⟩
  · have hij : i = j := f.le
    subst j
    let a : Tb := FirstCenterTag.marked (U := Ub) (W := Wb) i
    let F : Tb ⥤ Scheme.{u} := Fb
    let b : F.obj a ⟶ a.baseOpen.toScheme := pb a
    have hf : f = 𝟙 a := Subsingleton.elim _ _
    have hm : F.map f = 𝟙 (F.obj a) :=
      (congrArg (fun g : a ⟶ a => F.map g) hf).trans (F.map_id a)
    have hb : bb (𝟙 a) = 𝟙 a.baseOpen.toScheme := (Xb).homOfLE_rfl a.baseOpen
    have hn : bb f = 𝟙 a.baseOpen.toScheme :=
      (congrArg (fun g : a ⟶ a => bb g) hf).trans hb
    have hs : IsPullback (𝟙 (F.obj a)) b b (𝟙 a.baseOpen.toScheme) :=
      IsPullback.of_id_fst
    exact Eq.mp (congrArg₂
      (fun (g : F.obj a ⟶ F.obj a) (t : a.baseOpen.toScheme ⟶ a.baseOpen.toScheme) =>
        IsPullback g b b t) hm.symm hn.symm) hs
  · exact (show False from f.le).elim
  · exact actual_first_rees_off_open_cartesian_over_range
      (v := v j) (π := π) (hv := hv j) (I := I) (p := p) (hbase := hbase) (i := j)
      (hI := hI) (avoid := avoid j) (hp := owns j) (show R.val ≤ Ub j from f.le) R.property
  · exact IsPullback.id_vert ((Xb).homOfLE (show R.val ≤ S.val from f.le))

private def originalFirstReesNatTrans :
    let _ : (Cb).LocallyDirected := Db
    Fb ⟶ (Cb).functorOfLocallyDirected := by
  let _ : (Cb).LocallyDirected := Db
  refine { app := fun a => pb a, naturality := ?_ }
  intro a b f
  exact (original_first_rees_projection_local (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) f).w

def originalFirstRelativeGluingData :
    let _ : (Cb).LocallyDirected := Db
    (Cb).RelativeGluingData := by
  let _ : (Cb).LocallyDirected := Db
  refine { functor := Fb, natTrans := ?_, equifibered := ?_ }
  · exact originalFirstReesNatTrans (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
  · intro a b f
    exact original_first_rees_projection_local (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) f

local notation "Gb" => (originalFirstRelativeGluingData (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

def originalFirstGluedRees : Scheme.{u} := by
  let _ : (Cb).LocallyDirected := Db
  let d : (Cb).RelativeGluingData := Gb
  exact d.glued

def originalFirstGluedToProduct :
    originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) ⟶ Xb := by
  let _ : (Cb).LocallyDirected := Db
  let d : (Cb).RelativeGluingData := Gb
  exact d.toBase

def originalFirstGluedChart (a : Tb) :
    originalFirstReesPiece (π := π) (A := A) (v := v) (hv := hv) (I := I) a ⟶ originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) := by
  let _ : (Cb).LocallyDirected := Db
  let d : (Cb).RelativeGluingData := Gb
  exact colimit.ι d.functor a

theorem actual_original_first_glued_chart_cartesian (a : Tb) :
    IsPullback (pb a) (originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) a)
      a.baseOpen.ι (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) := by
  let _ : (Cb).LocallyDirected := Db
  let d : (Cb).RelativeGluingData := Gb
  exact d.isPullback_natTrans_ι_toBase a

end
end BiranII.OriginalFirstCenterRelativeGlued
