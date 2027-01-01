import BiranIIOriginalFirstGluedRelativeGraphSection
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! The actual selected affine ratio map used by Hlarge is étale on the same
original principal refinement, since its first leg is an open immersion. -/
namespace BiranII.OriginalFirstPhysicalSecondSelectedAffineEtale
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k R : Type u} [Field k] [CommRing R] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

variable (hI : I = ⨅ i, (BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

variable [Algebra k R]

open BiranII.OriginalFirstGluedRelativeGraphSection
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)
private abbrev physicalSecondReesBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

theorem actual_original_second_selected_affine_ratio_arrow_etale
    (t : R) (D : (physicalSecondReesBase R).Opens) :
    let S : Scheme.{u} := physicalSecondReesBase R
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    let inc : D.toScheme ⟶ S := D.ι
    let X : Scheme.{u} := pullback pX inc
    let xD : X ⟶ X₀ := pullback.fst pX inc
    let P : CommRingCat.{u} := CommRingCat.of (MvPolynomial (Fin 2) R)
    ∀ (V : X.affineOpens),
      let B : CommRingCat.{u} := Γ(X, V.val)
      let vv : Spec B ⟶ X := (show IsAffineOpen V.val from V.property).fromSpec
      ∀ (U : Scheme.{u}) (j : U ⟶ X₀) [_hOpen : IsOpenImmersion j]
        (etaU : U ⟶ Spec P) (hV : V.val ≤ xD ⁻¹ᵁ j.opensRange) (_hEtale : Etale etaU),
        let hRange : Set.range (vv ≫ xD) ⊆ Set.range j := by
          rintro _ ⟨x, rfl⟩
          have ha : IsAffineOpen V.val := V.property
          have hvr : Set.range vv = (V.val : Set ↥X) := ha.range_fromSpec
          have hx : vv x ∈ V.val :=
            Eq.mp (congrArg (fun W : Set ↥X => vv x ∈ W) hvr)
              (show vv x ∈ Set.range vv from ⟨x, rfl⟩)
          have hpoint := hV hx
          change xD (vv x) ∈ Set.range j at hpoint
          simpa only [Scheme.Hom.comp_apply] using hpoint
        let l : Spec B ⟶ U := IsOpenImmersion.lift j (vv ≫ xD) hRange
        Etale (l ≫ etaU) := by
  intro S X₀ pX inc X xD P V B vv U j hOpen etaU hV hEtale hRange l
  let _ : IsOpenImmersion xD :=
    inferInstanceAs (IsOpenImmersion (pullback.fst pX D.ι))
  let _ : IsOpenImmersion vv :=
    IsAffineOpen.isOpenImmersion_fromSpec (show IsAffineOpen V.val from V.property)
  have hl : l ≫ j = vv ≫ xD := IsOpenImmersion.lift_fac j (vv ≫ xD) hRange
  let _ : IsOpenImmersion (l ≫ j) :=
    hl.symm ▸ (inferInstance : IsOpenImmersion (vv ≫ xD))
  let _ : IsOpenImmersion l := IsOpenImmersion.of_comp l j
  let _ : Etale etaU := hEtale
  exact inferInstanceAs (Etale (l ≫ etaU))

end
end BiranII.OriginalFirstPhysicalSecondSelectedAffineEtale
