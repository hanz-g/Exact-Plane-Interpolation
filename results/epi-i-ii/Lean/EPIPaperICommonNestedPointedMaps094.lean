import EPIPaperICommonNestedDerivation094
import EPIPaperICommonNestedTangentVectors094

/-! I 2.6. The full tangent space of pointed morphisms of schemes at a rational point. -/

namespace EPI.Incidence.NormalDirections.Nested
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.ExtRow
open EPI.Incidence.NormalDirections.Tangent
open EPI.ExtRow.Thickening
open IsLocalRing
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}}

section
/-! Paper I, Proposition 2.6. The cotangent dual supplies actual scheme directions. -/
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  [(Spec (.of R)).Over (Spec (.of (ResidueField R)))]
  (s : ResidueField R →+* R) (hs : Function.RightInverse s (residue R))
  (base : (Spec (.of R)) ↘ Spec (.of (ResidueField R)) = Spec.map (CommRingCat.ofHom s))

/-- The closed point of the spectrum of the local ring. -/
abbrev closedPoint (R : Type u) [CommRing R] [IsLocalRing R] :
    Spec (.of (ResidueField R)) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (residue R))

/-- A functional on the cotangent space gives an actual pointed
morphism of schemes over the residue field. -/
def affinePoint (base : (Spec (.of R)) ↘ Spec (.of (ResidueField R)) =
    Spec.map (CommRingCat.ofHom s))
    (v : Module.Dual (ResidueField R) (CotangentSpace R)) :
    Directions (ResidueField R) (closedPoint R) := by
  refine ⟨Spec.map (CommRingCat.ofHom (tangentMap s hs v)),?_,?_⟩
  · unfold origin closedPoint
    rw [← Spec.map_comp]
    rfl
  · unfold dualBase
    rw [base,← Spec.map_comp,Spec.map_inj]
    ext a
    · exact hs a
    · exact tangentMap_snd s hs v a
end

section
/-! Paper I, Proposition 2.6. All and only pointed scheme maps. -/
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  [(Spec (.of R)).Over (Spec (.of (ResidueField R)))]
  (s : ResidueField R →+* R) (hs : Function.RightInverse s (residue R))
  (base : (Spec (.of R)) ↘ Spec (.of (ResidueField R)) = Spec.map (CommRingCat.ofHom s))

include base

/-- The pointed maps of schemes used in (2.2) contain no additional
directions beyond the cotangent dual of the local ring. -/
theorem affinePoint_bijective : Function.Bijective (affinePoint s hs base) := by
  constructor
  · intro v w h
    have e : tangentMap s hs v = tangentMap s hs w :=
      congrArg CommRingCat.Hom.hom (Spec.map_injective (congrArg Subtype.val h) :
        CommRingCat.ofHom (tangentMap s hs v) = CommRingCat.ofHom (tangentMap s hs w))
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := (maximalIdeal R).toCotangent_surjective x
    have q := DFunLike.congr_fun e (x : R)
    rw [tangent_entry,tangent_entry] at q
    exact congrArg TrivSqZeroExt.snd q
  · intro v
    let f := Spec.preimage v.val
    have h₀ : ∀ x, (f.hom x).fst = residue R x := by
      have e := v.property.1
      unfold origin closedPoint at e
      rw [← Spec.map_preimage v.val,← Spec.map_comp,Spec.map_inj] at e
      exact fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) x
    have h₁ : ∀ x, (f.hom (s x)).snd = 0 := by
      have e := (congrArg (v.val ≫ ·) base.symm).trans v.property.2
      unfold dualBase at e
      rw [← Spec.map_preimage v.val,← Spec.map_comp,Spec.map_inj] at e
      intro x
      exact congrArg TrivSqZeroExt.snd
        (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) x)
    refine ⟨directionOf f.hom h₀,Subtype.ext ?_⟩
    change Spec.map (CommRingCat.ofHom (tangentMap s hs (directionOf f.hom h₀))) = v.val
    rw [tangentMap_directionOf f.hom h₀ s hs h₁]
    exact Spec.map_preimage _
end

end
end EPI.Incidence.NormalDirections.Nested
