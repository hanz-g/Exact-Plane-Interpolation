import BiranIINativeReesHomogeneousCoordinates
import BiranIIOriginalFirstNativeReesOverlapRatios

/-! The exact affine restriction of the global native Rees Proj.map:
labelled ratios and constants are those of the original native chart. -/
namespace BiranII.NativeReesProjectiveAwayReadback
open AlgebraicGeometry CategoryTheory
open HomogeneousLocalization reesAlgebra MvPolynomial
open BiranII.NativeReesHomogeneousCoordinates BiranII.OriginalFirstNativeReesOverlapRatios
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v w

attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ : Type v} {k S : Type (max u v)} [CommRing k] [CommRing S]
variable (c : k →+* S) (J : Ideal S) (x : σ → S) (hx : ∀ a, x a ∈ J)

local notation "G" => (MvPolynomial.homogeneousSubmodule σ k)
local notation "T" => (reesAlgebra.grade J)
local notation "m" a:arg => (reesAlgebra.monomialDegreeOne (hx a))
local notation "g" => (nativeReesHomogeneousCoordinates c J x hx)

private theorem coord_mem (a : σ) :
    (MvPolynomial.X a : MvPolynomial σ k) ∈ G 1 :=
  (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X k a)

def nativeReesProjectiveAwayMap (a : σ) :
    Away G (MvPolynomial.X a) →+* Away T (m a) :=
  (Away.equivOfEq T (native_rees_homogeneous_coordinates_X c J x hx a)).toRingHom.comp
    (Away.map g (MvPolynomial.X a))

theorem native_rees_projective_away_map_ratio (a b : σ) :
    nativeReesProjectiveAwayMap c J x hx a (TauCeti.MvPolynomial.awayXRatio (R := k) a b) =
      firstNativeReesRatio J (hx a) (hx b) := by
  unfold nativeReesProjectiveAwayMap
  simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv,
    TauCeti.MvPolynomial.awayXRatio_def, Away.map_mk, Away.equivOfEq_mk]
  simp only [native_rees_homogeneous_coordinates_X, firstNativeReesRatio]

theorem native_rees_projective_away_map_scalar (a : σ) (r : k) :
    let HT : Type (max u v) := Away T (m a)
    let cHT : S →+* HT := algebraMap S HT
    nativeReesProjectiveAwayMap c J x hx a (algebraMap k (Away G (MvPolynomial.X a)) r) =
      cHT (c r) := by
  intro HT cHT
  let hm : (MvPolynomial.X a : MvPolynomial σ k) ∈ G 1 := coord_mem (k := k) a
  have h := Away.mk_zero_eq_algebraMap (𝒜 := G) hm r
  rw [← h]
  unfold nativeReesProjectiveAwayMap
  simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv,
    Away.map_mk, Away.equivOfEq_mk]
  have hScalar : g (algebraMap k (MvPolynomial σ k) r) =
      algebraMap S (reesAlgebra J) (c r) :=
    native_rees_homogeneous_coordinates_C c J x hx r
  have hh : cHT (c r) = algebraMap S HT (c r) := rfl
  simpa only [hScalar, Away.mk_zero_eq_algebraMap] using hh.symm

private theorem away_denominator_transport
    {B : Type w} [CommRing B] (K : Ideal B)
    {f t : reesAlgebra K} (he : f = t)
    (hf : f ∈ reesAlgebra.grade K 1) (ht : t ∈ reesAlgebra.grade K 1) :
    Spec.map (CommRingCat.ofHom (Away.equivOfEq (reesAlgebra.grade K) he).toRingHom) ≫
      Proj.awayι (reesAlgebra.grade K) f hf Nat.one_pos =
      Proj.awayι (reesAlgebra.grade K) t ht Nat.one_pos := by
  subst t
  simp [Away.equivOfEq, Spec.map_id]

theorem native_rees_projective_away_map_square
    (hJ : Ideal.span (Set.range x) = J) (a : σ) :
    Proj.awayι T (m a) (reesAlgebra.monomialDegreeOne_mem_grade (hx a)) Nat.one_pos ≫
      nativeReesProjectiveCoordinates c J x hx hJ =
      Spec.map (CommRingCat.ofHom (nativeReesProjectiveAwayMap c J x hx a)) ≫
        Proj.awayι G (MvPolynomial.X a) (coord_mem (k := k) a) Nat.one_pos := by
  let e : g (MvPolynomial.X a) = m a := native_rees_homogeneous_coordinates_X c J x hx a
  have he := away_denominator_transport J e
    (GradedRingHom.map_mem g (coord_mem (k := k) a)) (reesAlgebra.monomialDegreeOne_mem_grade (hx a))
  rw [← he, Category.assoc, nativeReesProjectiveCoordinates, Proj.awayι_comp_map,
    ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rfl

end
end BiranII.NativeReesProjectiveAwayReadback
