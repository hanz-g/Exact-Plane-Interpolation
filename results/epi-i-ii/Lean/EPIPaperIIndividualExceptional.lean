import EPIPaperISeamDirections

/-! Isolate the individual exceptional divisor before gluing its two directions. -/
namespace EPI.Incidence.Coble.MarkLine
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {K : Type u} [Field K]

open EPI.Incidence.Coble.ExceptionalWeight EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.RadialChart EPI.Incidence.Coble.PlaneBlowup
open MvPolynomial
attribute [local instance 2100] Field.toCommRing
variable {U : Ten → Fin 2 → K} {j : Ten}
variable (d : Separated U) (L : ProjectiveMarks.Window U j) (i : Fin 2)

abbrev Curve (U : Ten → Fin 2 → K) (j : Ten) := (ExceptionalWeight.point U j).subscheme
abbrev incl (U : Ten → Fin 2 → K) (j : Ten) := (ExceptionalWeight.point U j).subschemeι

theorem ideal : (incl U j).ker.comap (entry d L i) = (inside L i).ker := by
  rw [incl,ker_subschemeι,same d L i,entry_exceptional,inside_ideal]

def patch : SpecOf (Linear K) ⟶ Curve U j := overlay _ _ _ (ideal d L i)

theorem square : IsPullback (inside L i) (patch d L i) (entry d L i) (incl U j) :=
  overlay_square _ _ _ _

instance patch_open : IsOpenImmersion (patch d L i) := open_of_square (square d L i)

theorem patch_incl : patch d L i ≫ incl U j = inside L i ≫ entry d L i :=
  (square d L i).w.symm

theorem patch_base : patch d L i ≫ incl U j ≫ family U = Copies.projection K (Linear K) := by
  rw [← Category.assoc,patch_incl,Category.assoc,inside_base]

theorem cover (N : Neighborhoods U) (x : Curve U j) :
    ∃ i, x ∈ Set.range (patch d (N j) i) := by
  have s : incl U j x ∈ (ExceptionalWeight.point U j).support :=
    (ExceptionalWeight.point U j).range_subschemeι.le (Set.mem_range_self x)
  have miss {Y : Scheme.{u}} (f : Y ⟶ BlowCenter.Surface U)
      (p : (ExceptionalWeight.point U j).comap f = 1) : incl U j x ∉ Set.range f := by
    rw [one_eq_top,comap_eq_top_iff] at p
    rintro ⟨y,g⟩
    have n : y ∈ f ⁻¹ᵁ (ExceptionalWeight.point U j).support.compl := by rw [p]; trivial
    rw [← g] at s
    exact n s
  obtain ⟨k,i,l⟩ := (covering d N (incl U j x)).resolve_left (miss _ (off d j))
  have h : j = k := by
    by_contra n
    exact miss _ (other d _ i n) l
  subst k
  exact ⟨i,by rw [over_range (square d (N j) i)]; exact l⟩

end
end EPI.Incidence.Coble.MarkLine
