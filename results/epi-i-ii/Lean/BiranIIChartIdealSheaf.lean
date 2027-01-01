import BiranIIClosedIdealGamma

/-! Transport the restriction on global sections of an ideal sheaf through the affine chart
isomorphisms. -/
namespace BiranII
open CategoryTheory AlgebraicGeometry
noncomputable section
universe u v w
variable {X : Scheme.{u}} {A : Type v} [CommRing A] (a : A →+* Γ(X, ⊤)) (I : Ideal A)
variable {ι : Type*} (U : ι → X.affineOpens) (cover : (⨆ i, (U i).val) = ⊤)
variable {S : ι → Type w} [∀ i, CommRing (S i)] (e : ∀ i, Γ(X, (U i).val) ≃+* S i)
variable (r : ∀ i, Γ(X, ⊤) →+* S i)

def affineChartRestrict (i : ι) : Γ(X, ⊤) →+* Γ(X, (U i).val) :=
  (X.presheaf.map (homOfLE (le_top : (U i).val ≤ ⊤)).op).hom

def schemeExtendedIdeal : X.IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (I.map a)

include cover in
theorem mem_closedExtendedIdealGamma_iff (eqr : ∀ i, r i = (e i).toRingHom.comp (affineChartRestrict U i))
    (s : Γ(X, ⊤)) :
    s ∈ RingHom.ker (schemeExtendedIdeal a I).subschemeι.appTop.hom ↔
      ∀ i, r i s ∈ I.map ((r i).comp a) := by
  rw [mem_closedIdealGamma_iff _ U cover]
  constructor <;> intro h i
  · have hi := h i
    change affineChartRestrict U i s ∈ (schemeExtendedIdeal a I).ideal (U i) at hi
    rw [schemeExtendedIdeal, Scheme.IdealSheafData.ofIdealTop_ideal] at hi
    rw [eqr i, RingHom.comp_apply, ← Ideal.map_map, ← Ideal.map_map]
    exact Ideal.mem_map_of_mem _ hi
  · change affineChartRestrict U i s ∈ (schemeExtendedIdeal a I).ideal (U i)
    rw [schemeExtendedIdeal, Scheme.IdealSheafData.ofIdealTop_ideal]
    have hi := h i
    rw [eqr i, RingHom.comp_apply, ← Ideal.map_map, ← Ideal.map_map] at hi
    change affineChartRestrict U i s ∈
      Ideal.comap (e i).toRingHom
        (Ideal.map (e i).toRingHom ((I.map a).map (affineChartRestrict U i))) at hi
    rw [Ideal.comap_map_of_bijective _ (e i).bijective] at hi
    exact hi

end
end BiranII
