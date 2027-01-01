import EPIPaperICommonCoordinateOrdinary

/-! I, §7.1. The actual coordinate isomorphism, its evaluation on the mark and its compatibility with the residue field. -/

namespace EPI.FastChain.Coordinate
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open IsLocalRing Polynomial
universe u
variable {K : Type u} [Field K] {R Z : Scheme.{u}}
    {ρ : R ⟶ Spec (.of K)} {p : Spec (.of K) ⟶ R}

section
/-! I, §7.1. Reading regular functions via an explicit affine parameterization. -/
variable {Y : Scheme.{u}} {U : Z.Opens} {B : CommRingCat.{u}}

def functions (e : Spec B ≅ U.toScheme) : B ≃+* Γ(Z,U) :=
  ((Scheme.ΓSpecIso B).symm ≪≫ Scheme.Γ.mapIso e.symm.op ≪≫ U.topIso).commRingCatIsoToRingEquiv

theorem pull_functions (e : Spec B ≅ U.toScheme) (t : B) :
    e.hom.appTop (U.topIso.inv (functions e t)) = (Scheme.ΓSpecIso B).inv t := by
  change e.hom.appTop (U.topIso.inv (U.topIso.hom
    (e.inv.appTop ((Scheme.ΓSpecIso B).inv t)))) = _
  rw [← ConcreteCategory.comp_apply (f:=U.topIso.hom),Iso.hom_inv_id,ConcreteCategory.id_apply,
    ← ConcreteCategory.comp_apply,← Scheme.Hom.comp_appTop,Iso.hom_inv_id,
    Scheme.Hom.id_appTop,ConcreteCategory.id_apply]

theorem pull_injective (e : Spec B ≅ U.toScheme) :
    Function.Injective (fun t : Γ(Z,U) => e.hom.appTop (U.topIso.inv t)) := by
  have h : IsIso e.hom.appTop := by
    change IsIso (Scheme.Γ.map e.hom.op)
    infer_instance
  exact (ConcreteCategory.bijective_of_isIso e.hom.appTop).injective.comp
    (ConcreteCategory.bijective_of_isIso U.topIso.inv).injective

theorem through_open (j : Y ⟶ U.toScheme) (h : ⊤ ≤ (j ≫ U.ι) ⁻¹ᵁ U) (a : Γ(Z,U)) :
    (j ≫ U.ι).appLE U ⊤ h a = j.appTop (U.topIso.inv a) := by
  have b : ⊤ ≤ U.ι ⁻¹ᵁ U := fun x _ => x.property
  have c : U.topIso.inv = U.ι.app U ≫ U.toScheme.presheaf.map (homOfLE b).op := by
    rw [U.topIso_inv,U.ι_app]
    change Z.presheaf.map _ = Z.presheaf.map _ ≫ Z.presheaf.map _
    erw [← Functor.map_comp]
    rfl
  rw [Scheme.Hom.comp_appLE,c,← ConcreteCategory.comp_apply,Category.assoc]
  unfold Scheme.Hom.appTop
  erw [j.app_eq_appLE (U:=⊤),j.map_appLE]
  rfl
end

section
/-! I, §7.1. The coordinate isomorphism preserves the ground field and reads polynomial restrictions along the normalization. -/
open Pole EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {b : Z ⟶ Spec (.of K)} {D : FourPoint ρ p b}
namespace Chart
variable (A : Chart D)

def α : OpenLine A.z ≃+* Γ(Z,D.O) := functions A.toOpen

include A in
theorem aff : IsAffineOpen D.O := IsAffine.of_isIso A.toOpen.inv

def poly (t : K[X]) := A.α (algebraMap K[X] (OpenLine A.z) t)

theorem read (t : K[X]) :
    A.toOpen.hom.appTop (D.O.topIso.inv (A.poly t)) =
      (punctured A.z).appTop ((Scheme.ΓSpecIso (.of K[X])).inv t) := by
  rw [poly,α,pull_functions]
  exact ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap K[X] (OpenLine A.z)))) t

theorem scalar (t : K) :
    A.poly (C t) = Z.presheaf.map D.O.leTop.op
      (b.appTop ((Scheme.ΓSpecIso (.of K)).inv t)) := by
  apply pull_injective A.toOpen
  change A.toOpen.hom.appTop (D.O.topIso.inv (A.poly (C t))) = _
  rw [read]
  have a : (Scheme.ΓSpecIso (.of K[X])).inv (C t) =
      (base K).appTop ((Scheme.ΓSpecIso (.of K)).inv t) :=
    ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap K K[X]))) t
  have h : Z.presheaf.map D.O.leTop.op ≫ D.O.topIso.inv = D.O.ι.appTop := by
    erw [D.O.topIso_inv,D.O.ι_appTop,← CategoryTheory.Functor.map_comp]
    rfl
  simp only [a]
  change _ = A.toOpen.hom.appTop (D.O.topIso.inv (Z.presheaf.map D.O.leTop.op _))
  rw [← ConcreteCategory.comp_apply (f:=Z.presheaf.map D.O.leTop.op),h]
  have v : A.toOpen.hom ≫ D.O.ι ≫ b = punctured A.z ≫ base K := by
    rw [A.toOpen_ι_assoc,D.base,A.ground]
  rw [← ConcreteCategory.comp_apply,← Scheme.Hom.comp_appTop]
  exact ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop v.symm) _

end Chart
end

section
/-! I, §7.1. Restriction of a polynomial to the actual distinguished point is evaluation at zero. -/
open Pole EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {b : Z ⟶ Spec (.of K)} {D : FourPoint ρ p b}
namespace Chart
variable (A : Chart D)

theorem mark_lift :
    ∃ l : Spec (.of K) ⟶ Spec (.of (OpenLine A.z)), l ≫ punctured A.z = pt 0 ∧
      (l ≫ A.toOpen.hom) ≫ D.O.ι = p ≫ D.ν := by
  have v : Set.range (pt (0 : K)) ⊆ Set.range (punctured A.z) := by
    rintro _ ⟨x,rfl⟩
    rw [← A.in_ordinary]
    change (pt 0 ≫ A.j) x ∈ D.ν ⁻¹ᵁ D.O
    rw [A.zero,Subsingleton.elim x (closedPoint K)]
    exact D.inside
  let l := IsOpenImmersion.lift _ _ v
  have w : l ≫ punctured A.z = pt 0 := IsOpenImmersion.lift_fac _ _ _
  exact ⟨l,w,by rw [Category.assoc,A.toOpen_ι,← Category.assoc,w,← Category.assoc,A.zero]⟩

theorem eval_mark (f : K[X]) (e : ⊤ ≤ (p ≫ D.ν) ⁻¹ᵁ D.O) :
    (p ≫ D.ν).appLE D.O ⊤ e (A.poly f) = (Scheme.ΓSpecIso (.of K)).inv (f.eval 0) := by
  obtain ⟨l,h,k⟩ := A.mark_lift
  have u : ⊤ ≤ ((l ≫ A.toOpen.hom) ≫ D.O.ι) ⁻¹ᵁ D.O := by rwa [k]
  rw [← Scheme.Hom.congr_appLE _ k _ _ u e,through_open,Scheme.Hom.comp_appTop,
    ConcreteCategory.comp_apply,A.read,← ConcreteCategory.comp_apply,
    ← Scheme.Hom.comp_appTop,h]
  exact (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (evalRingHom (0 : K)))) f).symm

end Chart
end

section
/-! I, §7.1. The affine coordinate meets the mark ideal and induces the prescribed ground field structure. -/
open Pole EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {b : Z ⟶ Spec (.of K)} {D : FourPoint ρ p b}
namespace Chart
variable (A : Chart D)

theorem center_mem [IsSeparated b] :
    A.α (algebraMap K[X] (OpenLine A.z) X) ∈ (p ≫ D.ν).ker.ideal ⟨_,A.aff⟩ := by
  have := (p ≫ D.ν).isClosedImmersion_of_comp_eq_id (show (p ≫ D.ν) ≫ b = 𝟙 _ by
    rw [Category.assoc,D.base,D.mark])
  have u : ⊤ ≤ (p ≫ D.ν) ⁻¹ᵁ D.O := by
    intro x _
    rw [Subsingleton.elim x (closedPoint K)]
    exact D.inside
  rw [Scheme.Hom.ker_apply,RingHom.mem_ker]
  change (p ≫ D.ν).app D.O (A.poly X) = 0
  refine Eq.trans (value_eq (t:=0) u ?_) (map_zero ((p ≫ D.ν).app D.O).hom)
  rw [A.eval_mark,eval_X,map_zero,map_zero]

end Chart

open EPI.Incidence.Coble.TwoWeights.BinaryFrame (openAlgebra)
attribute [local instance] openAlgebra

theorem over_field [Z.Over (Spec (.of K))]
    {F : FourPoint ρ p (Z ↘ Spec (.of K))} (A : Chart F) (t : K) :
    A.α (algebraMap K[X] (OpenLine A.z) (C t)) = algebraMap K Γ(Z,F.O) t :=
  A.scalar _
end

end
end EPI.FastChain.Coordinate
