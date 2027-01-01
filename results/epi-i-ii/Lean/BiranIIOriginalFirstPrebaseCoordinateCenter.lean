import BiranIIOriginalFirstPrebaseCoordinateCoeff
import BiranIIOriginalFirstCenterChartRees

/-! The actual own marked coordinate chart has its literal original first
centre equal to the extension of the three coordinate axes ideal.
The exact whole selected origin-fibre kernel is an explicit premise;
étaleness by itself cannot replace this premise. -/
namespace BiranII.OriginalFirstPrebaseCoordinateCenter
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalSurfaceAffineZeroMark
open BiranII.OriginalSurfaceAffineParameterOpen BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstPrebaseCoordinateCoeff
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
theorem actual_original_first_prebase_local_center_is_coordinate_extension
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A)
    (hKer : RingHom.ker (AlgHom.toRingHom ρ) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a))) :
    let F := originalFirstPrebaseCoordinateCoeff coord
    let C : Ideal (MvPolynomial (Option (Fin 2)) k) :=
      Ideal.span (MvPolynomial.X '' (Set.univ : Set (Option (Fin 2))))
    C.map F = J := by
  intro F C
  rw [actual_first_center_chart_ideal_readback (v := v) (π := π) (hv := hv)
    (p := p) (hbase := hbase) (i := i) (I := I) (avoid := avoid) (hI := hI) (hp := hp), hKer]
  change (Ideal.span (MvPolynomial.X '' (Set.univ : Set (Option (Fin 2))))).map F =
    (Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a))).map Polynomial.C ⊔
      Ideal.span ({Polynomial.X} : Set (Polynomial A))
  rw [Ideal.map_span, Ideal.map_span, ← Ideal.span_union]
  apply congrArg Ideal.span
  ext z
  constructor
  · rintro ⟨_, ⟨j, _, rfl⟩, rfl⟩
    cases j with
    | none =>
      exact Or.inr (Set.mem_singleton_iff.mpr (actual_original_first_prebase_coordinate_parameter coord))
    | some j =>
      exact Or.inl ⟨_, ⟨j, rfl⟩, (actual_original_first_prebase_coordinate_axis coord j).symm⟩
  · rintro (⟨_, ⟨j, rfl⟩, rfl⟩ | hz)
    · exact ⟨MvPolynomial.X (some j), ⟨some j, Set.mem_univ _, rfl⟩,
        actual_original_first_prebase_coordinate_axis coord j⟩
    · rcases Set.mem_singleton_iff.mp hz with rfl
      exact ⟨MvPolynomial.X none, ⟨none, Set.mem_univ _, rfl⟩,
        actual_original_first_prebase_coordinate_parameter coord⟩

end
end BiranII.OriginalFirstPrebaseCoordinateCenter
