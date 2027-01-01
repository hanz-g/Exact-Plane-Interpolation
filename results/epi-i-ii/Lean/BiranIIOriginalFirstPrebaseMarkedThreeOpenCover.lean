import BiranIIOriginalFirstPrebaseThreeChartCover
import Mathlib.AlgebraicGeometry.Cover.Open

namespace BiranII.OriginalFirstPrebaseMarkedThreeOpenCover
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

open BiranII.OriginalFirstPrebaseThreeChartCover

include hI avoid in
def originalFirstPrebaseMarkedThreeOpenCover
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A)
    (hKer : RingHom.ker (AlgHom.toRingHom ρ) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a))) : (Proj (grade J)).OpenCover.{0} := by
  let F := originalFirstPrebaseCoordinateCoeff coord
  let s : Option (Fin 2) → Polynomial A := fun j => F (MvPolynomial.X j)
  let hSpan : Ideal.span (Set.range s) = J := actual_original_first_prebase_three_generators
    (π := π) (p := p) (hbase := hbase) (i := i) (v := v) (hv := hv) (I := I)
    (hI := hI) (avoid := avoid) (hp := hp) coord hKer
  let hs (j : Option (Fin 2)) : s j ∈ J := hSpan ▸ Ideal.subset_span ⟨j, rfl⟩
  let G := grade J
  let b (j : Option (Fin 2)) := monomialDegreeOne (hs j)
  let D (j : Option (Fin 2)) : Scheme.{u} :=
    Spec (CommRingCat.of (HomogeneousLocalization.Away G (b j)))
  let f (j : Option (Fin 2)) : D j ⟶ Proj G :=
    Proj.awayι G (b j) (monomialDegreeOne_mem_grade (hs j)) (by decide : 0 < (1 : ℕ))

  have hOpen : (⨆ j : Option (Fin 2), (f j).opensRange) = ⊤ :=
    actual_original_first_prebase_three_chart_cover
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) (hp := hp) coord hKer
  refine Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) (Option (Fin 2)) D f ?_ ?_
  · intro y
    have hy : y ∈ (⨆ j : Option (Fin 2), (f j).opensRange) :=
      hOpen.ge (show y ∈ (⊤ : (Proj G).Opens) from trivial)
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
    have hj' : y ∈ Set.range (f j) := hj
    obtain ⟨z, hz⟩ := hj'
    exact ⟨j, z, hz⟩
  · intro j
    change IsOpenImmersion (Proj.awayι G (b j) (monomialDegreeOne_mem_grade (hs j))
      (by decide : 0 < (1 : ℕ)))
    infer_instance

local notation "cov" => (originalFirstPrebaseMarkedThreeOpenCover
  (π := π) (p := p) (hbase := hbase) (i := i) (v := v) (hv := hv) (I := I)
  (hI := hI) (avoid := avoid) (hp := hp))

theorem actual_original_first_prebase_marked_cover_arrow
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
    ∀ j : Option (Fin 2),
      (cov coord hKer).f j =
        Proj.awayι G (b j) (monomialDegreeOne_mem_grade (hs j)) (by decide : 0 < (1 : ℕ)) := by
  intro F s hSpan hs G b j
  rfl

end
end BiranII.OriginalFirstPrebaseMarkedThreeOpenCover
