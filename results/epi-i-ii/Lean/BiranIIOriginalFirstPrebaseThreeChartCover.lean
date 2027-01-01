import BiranIIOriginalFirstPrebaseCoordinateCenter
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.RingTheory.ReesAlgebra.Grading

/-! The three actual generators (two original surface axes and the actual parameter) cover the
genuine local marked Proj. This is a cover of that same Proj, not the whole glued central fibre. -/
namespace BiranII.OriginalFirstPrebaseThreeChartCover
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


open BiranII.OriginalFirstPrebaseCoordinateCenter reesAlgebra

include hI avoid in
theorem actual_original_first_prebase_three_generators
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A)
    (hKer : RingHom.ker (AlgHom.toRingHom ρ) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a))) :
    let F := originalFirstPrebaseCoordinateCoeff coord
    let s : Option (Fin 2) → Polynomial A := fun j => F (MvPolynomial.X j)
    Ideal.span (Set.range s) = J := by
  intro F s
  have he : (Ideal.span (MvPolynomial.X '' (Set.univ : Set (Option (Fin 2))))).map F = J :=
    actual_original_first_prebase_local_center_is_coordinate_extension
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) (hp := hp) coord hKer
  have hset : Set.range s = F '' (MvPolynomial.X '' (Set.univ : Set (Option (Fin 2)))) := by
    ext z
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨_, ⟨j, Set.mem_univ _, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨j, _, rfl⟩, rfl⟩
      exact ⟨j, rfl⟩
  rw [hset, ← Ideal.map_span]
  exact he

theorem actual_original_first_prebase_three_chart_cover
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A)
    (hKer : RingHom.ker (AlgHom.toRingHom ρ) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a))) :
    let F := originalFirstPrebaseCoordinateCoeff coord
    let s : Option (Fin 2) → Polynomial A := fun j => F (MvPolynomial.X j)
    let hSpan : Ideal.span (Set.range s) = J := actual_original_first_prebase_three_generators
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) (hp := hp) coord hKer
    let hs (j : Option (Fin 2)) : s j ∈ J := hSpan ▸ Ideal.subset_span ⟨j, rfl⟩
    let G := grade J
    let b (j : Option (Fin 2)) := monomialDegreeOne (hs j)
    (⨆ j : Option (Fin 2), (Proj.awayι G (b j) (monomialDegreeOne_mem_grade (hs j))
      (by decide : 0 < (1 : ℕ))).opensRange) = ⊤ := by
  intro F s hSpan hs G b
  have hOpen : (⨆ j : Option (Fin 2), Proj.basicOpen G (b j)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top G b (irrelevant_eq_span_monomialDegreeOne hSpan).le
  exact (iSup_congr fun j => Proj.opensRange_awayι G (b j) (monomialDegreeOne_mem_grade (hs j))
    (by decide : 0 < (1 : ℕ))).trans hOpen

end
end BiranII.OriginalFirstPrebaseThreeChartCover
