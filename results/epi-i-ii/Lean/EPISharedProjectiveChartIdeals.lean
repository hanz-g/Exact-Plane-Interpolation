import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.RingTheory.MvPolynomial.Ideal

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite

universe u
/-! Glue principal ideals on the three standard charts of the projective plane.
Only equality of their restrictions to pairwise intersections is needed. -/
namespace EPI.Shared.ProjectiveChartIdeals

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {F : Type u} [Field F]
local notation "A50BR" => MvPolynomial (Fin 3) F
local notation "A50BG" => MvPolynomial.homogeneousSubmodule (Fin 3) F
local notation "A50BP" => Proj A50BG

private abbrev a50_standard (i : Fin 3) : (A50BP).Opens :=
  Proj.basicOpen A50BG (MvPolynomial.X i : A50BR)

private theorem a50_linear (i : Fin 3) :
    (MvPolynomial.X i : A50BR) ∈ A50BG (1 : ℕ) :=
  (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X F i)

/-- The literal target affine chart D₊(X_i), packaged as an affine open. -/
def chart (i : Fin 3) : (A50BP).affineOpens :=
  ⟨a50_standard i,
    Proj.isAffineOpen_basicOpen A50BG (MvPolynomial.X i : A50BR) (a50_linear i) (by decide)⟩

private theorem a50_cover : ⨆ i : Fin 3, (a50_standard (F := F) i) = ⊤ :=
  Proj.iSup_basicOpen_eq_top A50BG MvPolynomial.X (MvPolynomial.irrelevant_eq_span_X (Fin 3) F).le

private theorem a50_inter_affine (i j : Fin 3) :
    IsAffineOpen (a50_standard (F := F) i ⊓ a50_standard (F := F) j) := by
  change IsAffineOpen
    (Proj.basicOpen A50BG (MvPolynomial.X i : A50BR) ⊓
      Proj.basicOpen A50BG (MvPolynomial.X j : A50BR))
  rw [← Proj.basicOpen_mul]
  exact Proj.isAffineOpen_basicOpen A50BG _ (SetLike.mul_mem_graded (a50_linear i) (a50_linear j))
    (by decide : 0 < (1 : ℕ) + 1)

private theorem a50_preimage_affine (i j : Fin 3) :
    IsAffineOpen ((a50_standard (F := F) i).ι ⁻¹ᵁ a50_standard (F := F) j) := by
  rw [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (a50_standard (F := F) i).ι,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact a50_inter_affine i j

private theorem a50_inclusion_affine (i : Fin 3) : IsAffineHom (a50_standard (F := F) i).ι := by
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro x
  have hx : x ∈ ⨆ j : Fin 3, a50_standard (F := F) j :=
    (a50_cover (F := F)).ge (TopologicalSpace.Opens.mem_top x)
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact ⟨a50_standard j, hj, (chart j).property, a50_preimage_affine i j⟩

variable (Q : ∀ i : Fin 3, Γ((Proj (MvPolynomial.homogeneousSubmodule (Fin 3) F)), a50_standard (F := F) i))

private def a50_localIdeal (i : Fin 3) :
    ((a50_standard (F := F) i).toScheme).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop <|
    Ideal.span (Set.singleton ((a50_standard (F := F) i).topIso.inv.hom
      (Q i)))

def glued : (A50BP).IdealSheafData :=
  ⨅ i : Fin 3, (a50_localIdeal Q i).map (a50_standard (F := F) i).ι

private theorem a50_top_res (X : Scheme.{u}) (U : X.Opens) (W : U.toScheme.Opens) :
    U.topIso.inv ≫ U.toScheme.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op =
      X.presheaf.map (homOfLE (U.ι_image_le W)).op := by
  let V : X.Opens := U.ι ''ᵁ (⊤ : U.toScheme.Opens)
  let V' : X.Opens := U.ι ''ᵁ W
  let e : op U ⟶ op V := (eqToHom U.ι_image_top).op
  let r : op V ⟶ op V' := (homOfLE (U.ι.image_mono (le_top : W ≤ ⊤))).op
  let h : op U ⟶ op V' := (homOfLE (U.ι_image_le W)).op
  change X.presheaf.map e ≫ X.presheaf.map r = X.presheaf.map h
  exact (X.presheaf.map_comp e r).symm.trans
    (congrArg (fun k : op U ⟶ op V' => X.presheaf.map k) (Subsingleton.elim (e ≫ r) h))

private theorem a50_map_affine (i j : Fin 3) :
    let U := a50_standard (F := F) i
    let V := a50_standard (F := F) j
    let W := U.ι ⁻¹ᵁ V
    ((a50_localIdeal Q i).map U.ι).ideal (chart j) =
      ((Ideal.span {Q i}).map
        ((A50BP).presheaf.map (homOfLE (U.ι_image_le W)).op).hom).comap (U.ι.app V).hom := by
  dsimp only
  let U := a50_standard (F := F) i
  let V := a50_standard (F := F) j
  let W := U.ι ⁻¹ᵁ V
  let : IsAffineHom U.ι := a50_inclusion_affine i
  rw [Scheme.IdealSheafData.ideal_map _ _ _ (a50_preimage_affine i j)]
  unfold a50_localIdeal
  rw [Scheme.IdealSheafData.ofIdealTop_ideal]
  let a : Γ(A50BP, V) ⟶ Γ(U.toScheme, W) := U.ι.app V
  let r : Γ(U.toScheme, ⊤) ⟶ Γ(U.toScheme, W) :=
    U.toScheme.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op
  let s : Γ(A50BP, U) ⟶ Γ(U.toScheme, W) :=
    (A50BP).presheaf.map (homOfLE (U.ι_image_le W)).op
  let q : Γ(A50BP, U) := Q i
  change ((Ideal.span (Set.singleton (U.topIso.inv.hom q))).map r.hom).comap a.hom =
    ((Ideal.span (Set.singleton q)).map s.hom).comap a.hom
  have hr : (Ideal.span (Set.singleton (U.topIso.inv.hom q))).map r.hom =
      Ideal.span (Set.singleton (r.hom (U.topIso.inv.hom q))) :=
    (Ideal.map_span r.hom _).trans (congrArg Ideal.span Set.image_singleton)
  have hs : (Ideal.span (Set.singleton q)).map s.hom =
      Ideal.span (Set.singleton (s.hom q)) :=
    (Ideal.map_span s.hom _).trans (congrArg Ideal.span Set.image_singleton)
  have he : r.hom (U.topIso.inv.hom q) = s.hom q :=
    congrArg (fun k : Γ(A50BP, U) ⟶ Γ(U.toScheme, W) => k.hom q) (a50_top_res (A50BP) U W)
  exact congrArg (fun J : Ideal Γ(U.toScheme, W) => J.comap a.hom)
    (hr.trans ((congrArg (fun x : Γ(U.toScheme, W) => Ideal.span (Set.singleton x)) he).trans hs.symm))

private theorem a50_reindex_overlap {X : Scheme.{u}} {U V K L : X.Opens}
    (e : K = L) (hKU : K ≤ U) (hKV : K ≤ V) (hLU : L ≤ U) (hLV : L ≤ V)
    (I : Ideal Γ(X, U)) (J : Ideal Γ(X, V))
    (h : I.map (X.presheaf.map (homOfLE hKU).op).hom =
      J.map (X.presheaf.map (homOfLE hKV).op).hom) :
    I.map (X.presheaf.map (homOfLE hLU).op).hom =
      J.map (X.presheaf.map (homOfLE hLV).op).hom := by
  subst L
  exact h

variable (hOverlap : ∀ i j : Fin 3,
    let x : (MvPolynomial (Fin 3) F) := MvPolynomial.X i
    let y : (MvPolynomial (Fin 3) F) := MvPolynomial.X j
    let t : (MvPolynomial (Fin 3) F) := x * y
    let h₁ : Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) F) t ≤ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) F) x :=
      Proj.basicOpen_mono (MvPolynomial.homogeneousSubmodule (Fin 3) F) x t ⟨y, rfl⟩
    let h₂ : Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) F) t ≤ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) F) y :=
      Proj.basicOpen_mono (MvPolynomial.homogeneousSubmodule (Fin 3) F) y t ⟨x, mul_comm x y⟩
    (Ideal.span {Q i}).map
        (((Proj (MvPolynomial.homogeneousSubmodule (Fin 3) F))).presheaf.map (homOfLE h₁).op).hom =
      (Ideal.span {Q j}).map
        (((Proj (MvPolynomial.homogeneousSubmodule (Fin 3) F))).presheaf.map (homOfLE h₂).op).hom)

include hOverlap in
private theorem a50_each_summand (i j : Fin 3) :
    Ideal.span {Q j} ≤
      ((a50_localIdeal Q i).map (a50_standard (F := F) i).ι).ideal
        (chart j) := by
  let U := a50_standard (F := F) i
  let V := a50_standard (F := F) j
  let W := U.ι ⁻¹ᵁ V
  let S := U.ι ''ᵁ W
  have hS : S = U ⊓ V := by
    change U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = U ⊓ V
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  have hT : Proj.basicOpen A50BG
      ((MvPolynomial.X i : A50BR) * MvPolynomial.X j) = S :=
    (Proj.basicOpen_mul _ _ _).trans hS.symm
  have hU : S ≤ U := U.ι_image_le W
  have hV : S ≤ V := Set.image_preimage_subset U.ι V.carrier
  have hc :
      (Ideal.span {Q i}).map
          ((A50BP).presheaf.map (homOfLE hU).op).hom =
        (Ideal.span {Q j}).map
          ((A50BP).presheaf.map (homOfLE hV).op).hom :=
    a50_reindex_overlap hT _ _ hU hV _ _
      (hOverlap i j)
  rw [a50_map_affine Q i j]
  exact (Ideal.map_le_iff_le_comap (f := (U.ι.app V).hom)).mp hc.symm.le

private theorem a50_diagonal (i : Fin 3) :
    ((a50_localIdeal Q i).map (a50_standard (F := F) i).ι).ideal
        (chart i) =
      Ideal.span {Q i} := by
  let U := a50_standard (F := F) i
  have : IsIso (U.ι.app U) := Scheme.Hom.isIso_app _ _ (by simp)
  rw [a50_map_affine Q i i]
  change ((_ : Ideal Γ(A50BP, U)).map (U.ι.app U).hom).comap (U.ι.app U).hom = _
  exact Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso (U.ι.app U))

include hOverlap in
theorem glued_chart (j : Fin 3) :
    (glued Q).ideal
        (chart j) =
      Ideal.span {Q j} := by
  unfold glued
  rw [Scheme.IdealSheafData.ideal_iInf, iInf_apply]
  exact le_antisymm ((iInf_le _ j).trans_eq (a50_diagonal Q j))
    (le_iInf fun i => a50_each_summand Q hOverlap i j)

end
end EPI.Shared.ProjectiveChartIdeals
