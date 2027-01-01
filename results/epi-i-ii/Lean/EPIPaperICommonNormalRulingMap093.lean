import EPIPaperICommonNormalDiskPencil093
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.TwistingSheaf

/-! Paper I, Section 2. From two generators of a line bundle to a projective line morphism over the ground. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {K : Type u} [Field K] {X Y Z : Scheme.{u}}

section
/-! Remove the common line while preserving epimorphy. -/
variable (A B : InvertibleSheaf X)

theorem remove_common_line (p : A.obj ⊞ A.obj ⟶ B.obj) [Epi p] :
    ∃ q : (𝟙_ X.Modules) ⊞ (𝟙_ X.Modules) ⟶ (B.tensorProduct A.dual).obj, Epi q := by
  let F := A.tensorRightDualEquivalence.functor
  let : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  let e : 𝟙_ X.Modules ≅ F.obj A.obj := A.evaluationDualIso.symm
  let m := biprod.mapIso e e ≪≫ (F.mapBiprod A.obj A.obj).symm
  let r : F.obj B.obj ≅ (B.tensorProduct A.dual).obj := B.obj.tensorUnderlyingIso A.dual.obj
  exact ⟨m.hom ≫ F.map p ≫ r.hom,by infer_instance⟩
end

section
/-! The two resulting sections cover the entire scheme, detected by residue skyscrapers. -/
open TauCeti.AlgebraicGeometry (exists_skyscraperResidueFieldHom_ne_zero mem_nonvanishingLocus_of_app_ne_zero)
variable (M : InvertibleSheaf X)

theorem residue_zero (x : X) (φ : M.obj ⟶ Scheme.skyscraperResidueField x)
    (s : 𝟙_ X.Modules ⟶ M.obj) (h : x ∉ M.obj.nonvanishingLocus (M.obj.unitHomEquivTop s)) :
    s ≫ φ = 0 := by
  have a : φ.app ⊤ (M.obj.unitHomEquivTop s) = 0 := by
    by_contra v
    exact h (mem_nonvanishingLocus_of_app_ne_zero (U:=⊤) (by trivial) φ _ v)
  apply (Scheme.skyscraperResidueField x).unitHomEquivTop.injective
  exact (M.obj.unitHomEquivTop_comp s φ).trans
    (a.trans (unitHomEquivTop_zero _).symm)

theorem cover_quotient (q : (𝟙_ X.Modules) ⊞ (𝟙_ X.Modules) ⟶ M.obj) [Epi q] :
    ∃ s : ULift.{u} (Fin 2) → Γ(M.obj,⊤), (⨆ i, M.obj.nonvanishingLocus (s i)) = ⊤ := by
  let r := M.obj.unitHomEquivTop (biprod.inl ≫ q)
  let t := M.obj.unitHomEquivTop (biprod.inr ≫ q)
  let s : ULift.{u} (Fin 2) → Γ(M.obj,⊤) := fun i => if i.down = 0 then r else t
  refine ⟨s,top_unique ?_⟩
  intro x _
  obtain ⟨φ,hφ⟩ := exists_skyscraperResidueFieldHom_ne_zero (M:=M.obj) x
  by_contra h
  have a := fun i (v : x ∈ M.obj.nonvanishingLocus (s i)) =>
    h ((le_iSup (fun j => M.obj.nonvanishingLocus (s j)) i) v)
  apply hφ
  apply (cancel_epi q).mp
  rw [comp_zero]
  apply biprod.hom_ext'
  · rw [comp_zero,← Category.assoc]
    exact residue_zero M x φ _ (a ⟨0⟩)
  · rw [comp_zero,← Category.assoc]
    exact residue_zero M x φ _ (a ⟨1⟩)
end

section
/-! From the common line quotient to the actual projective map and the degree-one twist. -/
open EPI.ExtRow.Thickening
variable (p : X ⟶ Spec (.of K))

abbrev fibreGrade (K : Type u) [CommRing K] :=
  MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 2)) K

abbrev fibreLine (K : Type u) [CommRing K] := Proj (fibreGrade K)

abbrev fibreBase (K : Type u) [CommRing K] : fibreLine K ⟶ Spec (.of K) :=
  Proj.toSpecCoeff (fibreGrade K) (R:=K)

theorem recover_base :
    X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (baseScalar p)) = p := by
  change X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ p.appTop) = p
  rw [Spec.map_comp,← Category.assoc,← Scheme.toSpecΓ_naturality,Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv,Category.comp_id]

/-- A quotient of two copies of A onto B defines a projective map
over the specified ground morphism with pullback B ⊗ Aᵛ. -/
theorem quotient_projection (A B : InvertibleSheaf X) (t : A.obj ⊞ A.obj ⟶ B.obj) [Epi t] :
    ∃ z : X ⟶ fibreLine K, z ≫ fibreBase K = p ∧
      Nonempty ((Scheme.Modules.pullback z).obj (Proj.twistingSheaf (fibreGrade K) 1) ≅
        (B.tensorProduct A.dual).obj) := by
  obtain ⟨q,h⟩ := remove_common_line A B t
  let M := B.tensorProduct A.dual
  obtain ⟨s,r⟩ := cover_quotient M q
  exact ⟨M.projectiveMap s (baseScalar p) r,
    (M.projectiveMap_toSpecCoeff s (baseScalar p) r).trans (recover_base p),
    ⟨M.projectiveMapPullbackTwistingSheafIso s (baseScalar p) r⟩⟩
end

section
/-! Class of the invertible quotient in the two rulings. -/
open TauCeti.AlgebraicGeometry.LineBundleClass

abbrev fibreTwist (K : Type u) [CommRing K] (n : ℤ) : InvertibleSheaf (fibreLine K) :=
  ⟨Proj.twistingSheaf (fibreGrade K) n,Proj.isInvertible_twistingSheaf_of_iSup_eq_top
    (𝒜:=fibreGrade K) MvPolynomial.X MvPolynomial.X_mem_homogeneousSubmodule
    (Proj.iSup_basicOpen_X_eq_top K _) n⟩

theorem fibre_twist (n : ℤ) : mk (fibreTwist K n) = mk (fibreTwist K 1) ^ n :=
  Proj.lineBundleClass_twistingSheaf_eq_zpow (𝒜:=fibreGrade K)
    MvPolynomial.X MvPolynomial.X_mem_homogeneousSubmodule (Proj.iSup_basicOpen_X_eq_top K _) n

theorem quotient_class (p : X ⟶ Spec (.of K)) (A B : InvertibleSheaf X)
    (t : A.obj ⊞ A.obj ⟶ B.obj) [Epi t] :
    ∃ z : X ⟶ fibreLine K, z ≫ fibreBase K = p ∧
      mk B = mk A * LineBundleClass.pullback z (mk (fibreTwist K 1)) := by
  obtain ⟨z,h,e⟩ := quotient_projection p A B t
  have u : LineBundleClass.pullback z (mk (fibreTwist K 1)) = mk (B.tensorProduct A.dual) := by
    rw [LineBundleClass.pullback_mk,mk_eq_mk_iff]
    exact e
  refine ⟨z,h,?_⟩
  rw [u,mk_tensorProduct,← inv_mk,mul_comm (mk B),← mul_assoc,mul_inv_cancel,one_mul]
end

end
end EPI.Incidence.Coble.NormalPencil
