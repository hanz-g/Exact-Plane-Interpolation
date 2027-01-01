import BiranIIOriginalFirstCenterChartRees

/-! Either of the original two centred chart coordinates lies in the same original labelled first centre. -/
namespace BiranII.OriginalFirstPrebaseSelectedAxisMembership
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalSurfaceAffineZeroMark
open BiranII.OriginalSurfaceAffineParameterOpen BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (i : ι)
variable (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
variable (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)
variable (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker)
variable (avoid : ∀ l, l ≠ i → Disjoint (Set.range v) (Set.range (p l)))
variable (hp : Set.range (p i) ⊆ Set.range v)

local notation "J" => (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I))
local notation "ρ" => (originalSurfaceAffinePointCoeff
  (v := v) (p := p i) (π := π) (hp := hp) (hv := hv) (hpk := hbase i))

include hI avoid in
theorem actual_first_prebase_selected_axis_mem_center
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A) (a : Fin 2)
    (atOrigin : ρ (coord (MvPolynomial.X a)) = 0) :
    (Polynomial.C (coord (MvPolynomial.X a))) ∈ J := by
  rw [actual_first_center_chart_ideal_readback (v := v) (π := π) (hv := hv)
    (p := p) (hbase := hbase) (i := i) (I := I) (avoid := avoid) (hI := hI) (hp := hp)]
  let M : Ideal (Polynomial A) := (RingHom.ker (AlgHom.toRingHom ρ)).map Polynomial.C
  let T : Ideal (Polynomial A) := Ideal.span ({Polynomial.X} : Set (Polynomial A))
  have ha : coord (MvPolynomial.X a) ∈ RingHom.ker (AlgHom.toRingHom ρ) :=
    RingHom.mem_ker.mpr atOrigin
  have hm : Polynomial.C (coord (MvPolynomial.X a)) ∈ M :=
    Ideal.mem_map_of_mem Polynomial.C ha
  have hle : M ≤ M ⊔ T := le_sup_left
  exact hle hm

end
end BiranII.OriginalFirstPrebaseSelectedAxisMembership
