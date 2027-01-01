import EPI.ValuedArcResidue

/-! A valuation extension of the same one-parameter place with unchanged residue field. A single ring works simultaneously for all geometric points. -/
namespace EPI.Incidence.Coble.ValuedArc
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {ι₀ : PowerSeries K →+* A} {g : A →+* Geometric K} {q : A →+* L}
variable {e : K →+* L}

structure Model (K : Type*) [Field K] where
  V : ValuationSubring (Geometric K)
  ι : PowerSeries K →+* V
  reduce : V →+* K
  upstairs : V.subtype.comp ι = genericMap K
  downstairs : reduce.comp ι = PowerSeries.constantCoeff
  unit : ∀ ⦃x : V⦄, reduce x ≠ 0 → IsUnit x

theorem model_exists (K : Type*) [Field K] [IsAlgClosed K] : Nonempty (Model K) := by
  obtain ⟨V,t,h⟩ := IsLocalRing.exists_factor_valuationRing (genericMap K)
  let i : PowerSeries K →+* V := (genericMap K).codRestrict V.toSubring t
  have u : V.subtype.comp i = genericMap K := rfl
  have g : IsLocalHom i := h
  let r := IsLocalRing.residue V
  let φ := (r.comp i).comp PowerSeries.C
  have s : r.comp i = φ.comp PowerSeries.constantCoeff := residue_constant g
  have a := residue_bijective V.subtype_injective u s IsLocalRing.residue_surjective
  let e := RingEquiv.ofBijective φ a
  refine ⟨⟨V,i,e.symm.toRingHom.comp r,u,?_,?_⟩⟩
  · ext x
    change e.symm (r.comp i x) = _
    rw [s]
    exact e.symm_apply_apply _
  intro x m
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  intro k
  apply m
  change e.symm (r x) = 0
  rw [show r x = 0 from k,map_zero]

def Model.place (m : Model K) : Place m.V K (Geometric K) where
  special := m.reduce
  generic := m.V.subtype
  onto x := ⟨m.ι (PowerSeries.C x),(DFunLike.congr_fun m.downstairs _).trans
    (PowerSeries.constantCoeff_C _)⟩
  inj := m.V.subtype_injective
  unit := m.unit

theorem Model.change (m : Model K) {x : K} {y : Geometric K} (h : Related (standard K) x y) :
    Related m.place x y := by
  obtain ⟨z,rfl,rfl⟩ := h
  exact ⟨m.ι z,DFunLike.congr_fun m.downstairs z,DFunLike.congr_fun m.upstairs z⟩

end
end EPI.Incidence.Coble.ValuedArc
