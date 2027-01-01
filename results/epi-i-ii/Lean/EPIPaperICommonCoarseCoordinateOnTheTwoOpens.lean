import EPIPaperICommonCoarseTwoActualRestrictions

/-! I, §7.5. The chosen parameter is regular at the given point and invertible on the far ordinary open. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens} {x : X}

section
/-! I, §7.5. The marked polynomial coordinate is invertible everywhere else on the punctured normalization. -/
open Pole IsLocalRing Polynomial
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
open Coordinate (line pt punctured fiber_at)
variable {K : Type u} [Field K] {S : Scheme.{u}}
    {ρ : S ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ S} {b : Y ⟶ Spec (.of K)}
    {D : FourPoint ρ o b} (A : Coordinate.Chart D)

theorem parameter_nonzero {y : Y} (t : y ∈ D.O)
    (h : y ≠ (o ≫ D.ν) (closedPoint K)) : y ∈ Y.basicOpen (A.poly Polynomial.X) := by
  let u := A.toOpen.inv ⟨y,t⟩
  have e : (A.toOpen.hom ≫ D.O.ι) u = y := by
    change (A.toOpen.inv ≫ A.toOpen.hom ≫ D.O.ι) ⟨y,t⟩ = y
    rw [Iso.inv_hom_id_assoc]
    rfl
  have n : punctured A.z u ≠ pt 0 (closedPoint K) := by
    intro w
    apply h
    rw [A.toOpen_ι] at e
    rw [← e,Scheme.Hom.comp_apply,w]
    change (pt 0 ≫ A.j ≫ D.ν) _ = _
    rw [← Category.assoc,A.zero]
  have g : u ∈ (punctured A.z) ⁻¹ᵁ (line K).basicOpen
      ((Scheme.ΓSpecIso (.of (Polynomial K))).inv Polynomial.X) := by
    rw [basicOpen_eq_of_affine]
    change Polynomial.X ∉ (punctured A.z u).asIdeal
    simpa only [map_zero,sub_zero] using mt (fiber_at 0 (punctured A.z u)).mp n
  rw [Scheme.preimage_basicOpen_top,← A.read,← Scheme.preimage_basicOpen_top] at g
  rw [← Scheme.Opens.ι_image_basicOpen_topIso_inv]
  exact ⟨A.toOpen.hom u,g,e⟩
end

section
/-! I, §7.5. On any affine neighbourhood the parameter lies in the marked ideal. Away from the marked point it is a unit. -/
open Pole IsLocalRing Polynomial
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
open Coordinate (line pt punctured fiber_at)
variable {K : Type u} [Field K] {S : Scheme.{u}}
    {ρ : S ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ S} {b : Y ⟶ Spec (.of K)}
    {D : FourPoint ρ o b} (A : Coordinate.Chart D)
open Scheme.IdealSheafData
variable {i : Y ⟶ X} {J : Y.Opens} {I : X.IdealSheafData}

theorem parameter_off_mark (w : I.comap i = (o ≫ D.ν).ker) :
    IsUnit ((parameterOn A
      (inf_le_left : D.O ⊓ i ⁻¹ᵁ I.support.compl ≤ D.O)).φ Polynomial.X) := by
  apply ordinary_unit
  intro y k
  refine parameter_nonzero A k.1 ?_
  intro e
  have s : y ∈ ((I.comap i).support : Set Y) := by
    rw [w,Scheme.Hom.support_ker]
    exact subset_closure ⟨closedPoint K,e.symm⟩
  rw [support_comap] at s
  exact k.2 s

theorem parameter_at_mark [IsSeparated b] (w : J ≤ D.O) (h : IsAffineOpen J) :
    (parameterOn A w).φ Polynomial.X ∈ (o ≫ D.ν).ker.ideal ⟨_,h⟩ :=
  (o ≫ D.ν).ker.ideal_le_comap_ideal (U:=⟨J,h⟩) (V:=⟨D.O,A.aff⟩) w A.center_mem
end

end
end EPI.FastChain.Coarse
