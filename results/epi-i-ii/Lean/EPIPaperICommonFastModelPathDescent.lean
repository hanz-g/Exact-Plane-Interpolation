import EPIPaperICommonFastModelThreePieces

/-! I, §7.1. Descent from the main line after matching both pairs. -/

namespace EPI.Incidence.Coble.AlgebraicGerm.FastModel
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.ActualNormalConnecting
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TwoWeights.BinaryFrame
universe u
variable {K : Type u} [Field K]
open Scheme.Modules CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineSourceIso
open EPI.NativeBinaryClosedUnionHOne
variable {X Y Z C S : Scheme.{u}} {I J : X.IdealSheafData}
open TauCeti (tensorPow)
open CategoryTheory.Functor MonoidalCategory
variable (j : Y ⟶ X) {M N : X.Modules} {L : InvertibleSheaf X}

section
/-! I, §7.1. The schematic trace of a path is exactly its two points on the line. -/
variable {R D : Scheme.{u}} {f : X ⟶ Z} {π : X ⟶ S} {r : R ⟶ X}
    {l : Y ⟶ X} {p q : S ⟶ R}

theorem Loop.trace [IsClosedImmersion r] (e : Loop f π r l p q) :
    l.ker.comap r = p.ker ⊓ q.ker := by
  have h := e.cut
  have v : r.ker ≤ (p ≫ r).ker ⊓ (q ≫ r).ker := le_sup_left.trans h.le
  have a := congrArg (fun i => i.comap r) h
  rw [comap_sup,(r.ker.le_ker_iff_comap_eq_bot r).mp le_rfl,bot_sup_eq,
    same_intersection r _ _ (v.trans inf_le_left) (v.trans inf_le_right),
    Scheme.Hom.comap_ker_comp_of_isClosedImmersion,Scheme.Hom.comap_ker_comp_of_isClosedImmersion] at a
  exact a

def on_pair (p q : S ⟶ R) {W : R.Opens} (a b : Γ(R,W)) : Prop :=
  p.app W a = p.app W b ∧ q.app W a = q.app W b

theorem Loop.vanish [IsClosedImmersion r] [QuasiCompact p] [QuasiCompact q]
    (e : Loop f π r l p q) {W : R.Opens} {a b : Γ(R,W)}
    (h : on_pair p q a b) : a - b ∈ (l.ker.comap r).sections W := by
  rw [e.trace,sections_inf]
  exact ⟨ker_sections p W _ (by rw [_root_.map_sub,h.1,sub_self]),
    ker_sections q W _ (by rw [_root_.map_sub,h.2,sub_self])⟩
end

section
/-! I, §7.1. Extend a compatible function to the semistable model, then descend along the contraction. -/
variable {R : Scheme.{u}} {f : X ⟶ Z} {π : X ⟶ S} {ρ : R ⟶ S}
namespace Paired
variable (d : Paired f π ρ)

theorem descend [IsContraction f] [IsSeparated ρ] (V : Z.Opens)
    (s : Γ(R,d.ν ⁻¹ᵁ V)) (a b : Γ(X,f ⁻¹ᵁ V))
    (h : on_pair (d.ends 0) (d.ends 1) s (d.root.app _ a))
    (k : on_pair (d.ends 2) (d.ends 3) s (d.root.app _ b)) :
    ∃ t : Γ(Z,V), d.ν.app V t = s ∧
      d.i.app _ (f.app V t) = d.i.app _ a ∧ d.j.app _ (f.app V t) = d.j.app _ b := by
  have := d.closed
  have := d.ci
  have := d.cj
  have m (t : Fin 4) : IsClosedImmersion (d.ends t) :=
    (d.ends t).isClosedImmersion_of_comp_eq_id (d.rational t)
  obtain ⟨z,rz,iz,jz⟩ := glue_three (U:=f ⁻¹ᵁ V) d.root d.i d.j d.cover d.disjoint s a b
    (d.first.vanish h) (d.last.vanish k)
  obtain ⟨t,rfl⟩ := (ConcreteCategory.bijective_of_isIso (f.app V)).surjective z
  exact ⟨t,rz,iz,jz⟩

end Paired
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
