import EPIPaperICommonFastModelPathDescent

/-! I, §7.1. A descended regular function separates the two contracted points. -/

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
/-! I, §7.1. A regular function on the line with values zero on the first pair and one on the other. -/
variable {R : Scheme.{u}} {f : X ⟶ Z} {π : X ⟶ S} {ρ : R ⟶ S}
namespace Paired
variable (d : Paired f π ρ)

theorem traces_disjoint :
    ((d.ends 0).ker ⊓ (d.ends 1).ker) ⊔ ((d.ends 2).ker ⊓ (d.ends 3).ker) = ⊤ := by
  have := d.closed
  rw [← d.first.trace,← d.last.trace,← comap_sup,d.disjoint,comap_top]

theorem interpolate [IsSeparated ρ] {W : R.Opens} (v : IsAffineOpen W) :
    ∃ s : Γ(R,W), on_pair (d.ends 0) (d.ends 1) s 0 ∧ on_pair (d.ends 2) (d.ends 3) s 1 := by
  have m (t : Fin 4) : IsClosedImmersion (d.ends t) :=
    (d.ends t).isClosedImmersion_of_comp_eq_id (d.rational t)
  let A := (d.ends 0).ker ⊓ (d.ends 1).ker
  let B := (d.ends 2).ker ⊓ (d.ends 3).ker
  have o : (1 : Γ(R,W)) ∈ (A ⊔ B).ideal ⟨W,v⟩ := by
    rw [show A ⊔ B = ⊤ from d.traces_disjoint];trivial
  change (1 : Γ(R,W)) ∈ A.ideal ⟨W,v⟩ ⊔ B.ideal ⟨W,v⟩ at o
  obtain ⟨s,u,t,z,h⟩ := Submodule.mem_sup.mp o
  have val {i : Fin 4} {a : Γ(R,W)} (h : a ∈ (d.ends i).ker.ideal ⟨W,v⟩) :
      (d.ends i).app W a = 0 := by
    rw [Scheme.Hom.ker_apply,RingHom.mem_ker] at h
    exact h
  refine ⟨s,⟨?_,?_⟩,?_,?_⟩
  · rw [map_zero, val (i:=0) u.1]
  · rw [map_zero, val (i:=1) u.2]
  · rw [← h,_root_.map_add,val (i:=2) z.1,add_zero]
  rw [← h,_root_.map_add,val (i:=3) z.2,add_zero]

end Paired
end

section
/-! I, §7.1. A descended regular function distinguishes the two contracted points. -/
variable {R : Scheme.{u}} {f : X ⟶ Z} {π : X ⟶ S} {ρ : R ⟶ S}
namespace Paired
variable (d : Paired f π ρ)

theorem separator [IsContraction f] [IsSeparated ρ] [IsFinite d.ν]
    {V : Z.Opens} (v : IsAffineOpen V) :
    ∃ t : Γ(Z,V), (d.ends 0 ≫ d.ν).app V t = 0 ∧ (d.ends 2 ≫ d.ν).app V t = 1 := by
  obtain ⟨s,a,b⟩ := d.interpolate (v.preimage d.ν)
  obtain ⟨t,h,-,-⟩ := d.descend V s 0 1 (by rw [map_zero];exact a) (by rw [map_one];exact b)
  refine ⟨t,?_,?_⟩
  · change (d.ends 0).app _ (d.ν.app V t) = 0
    rw [h,a.1,map_zero]
  change (d.ends 2).app _ (d.ν.app V t) = 1
  rw [h,b.1,map_one]

theorem distinct_nodes [IsContraction f] [IsSeparated ρ] [IsFinite d.ν]
    {V : Z.Opens} (v : IsAffineOpen V) {x y : S} (h : d.ν (d.ends 2 y) ∈ V) :
    d.ν (d.ends 0 x) ≠ d.ν (d.ends 2 y) := by
  obtain ⟨t,a,b⟩ := d.separator v
  have m : d.ν (d.ends 2 y) ∈ Z.basicOpen t := by
    change y ∈ (d.ends 2 ≫ d.ν) ⁻¹ᵁ Z.basicOpen t
    rw [Scheme.Hom.preimage_basicOpen,b,Scheme.basicOpen_one]
    exact h
  intro e
  rw [← e] at m
  change x ∈ (d.ends 0 ≫ d.ν) ⁻¹ᵁ Z.basicOpen t at m
  rw [Scheme.Hom.preimage_basicOpen,a,Scheme.basicOpen_zero] at m
  exact m

end Paired
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
