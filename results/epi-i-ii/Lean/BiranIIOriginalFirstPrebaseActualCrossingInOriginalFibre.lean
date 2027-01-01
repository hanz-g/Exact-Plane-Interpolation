import BiranIIOriginalFirstPrebaseActualCrossingBundle
import BiranIIOriginalFirstStandardReesZeroFibre

/-! The very same native cut that has the étale crossing chart is an
open in the actual first absolute fibre. Both maps are over the
original ground field, with the original first glued chart kept. -/
namespace BiranII.OriginalFirstPrebaseActualCrossingInOriginalFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstGluedStandardReesChart
open BiranII.OriginalFirstAffineParameterZeroFibre BiranII.OriginalPointedCoordinateGraph reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Gri" i:arg => (grade (Jb i))
local notation "Hi" i:arg h:arg => (HomogeneousLocalization.Away (Gri i) (reesAlgebra.monomialDegreeOne h))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "std" => (originalFirstGluedStandardReesChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstStandardReesZeroFibre BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstFixedEtaleQuotientChart
open BiranII.OriginalFirstPrebaseActualCrossingBundle
open BiranII.OriginalFirstPrebaseActualAxisChartBundle
open BiranII.OriginalFirstPrebaseCoordinateCoeff
open BiranII.OriginalFirstPrebaseCoordinateCenter
open BiranII.OriginalFirstFixedTensorCoordinateBundle

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))


structure FixedCrossingInsideFirstFibre
    {P H : Type u} [CommRing P] [CommRing H] {X T : Scheme.{u}}
    {η : P →+* H} {I₀ : Ideal P} {Jτ : Ideal H}
    (param : X ⟶ T) (z : Spec (CommRingCat.of k) ⟶ T)
    (β : Spec (CommRingCat.of H) ⟶ X) (κ : k →+* P ⧸ I₀)
    (cut : FixedEtaleQuotientChart η I₀ Jτ) where
  inclusion : Spec (CommRingCat.of (H ⧸ Jτ)) ⟶ pullback param z
  over_native : IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk Jτ)))
    inclusion β (pullback.fst param z)
  isOpen : IsOpenImmersion inclusion
  over_ground : inclusion ≫ pullback.snd param z =
    Spec.map (CommRingCat.ofHom cut.θ) ≫ Spec.map (CommRingCat.ofHom κ)

private theorem fixed_spec_square_ring_comp
    {P S H Q : Type u} [CommRing P] [CommRing S] [CommRing H] [CommRing Q]
    (f : P →+* S) (g : S →+* H) (b : P →+* Q) (d : Q →+* H)
    (h : Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom d) ≫ Spec.map (CommRingCat.ofHom b)) :
    g.comp f = d.comp b := by
  have hCat : CommRingCat.ofHom f ≫ CommRingCat.ofHom g =
      CommRingCat.ofHom b ≫ CommRingCat.ofHom d :=
    Spec.map_injective (by simpa only [Spec.map_comp] using h)
  exact congrArg (fun a : CommRingCat.of P ⟶ CommRingCat.of H => a.hom) hCat

def originalFirstPrebaseActualCrossingInOriginalFibre
    (i : ι) (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (hEtale : Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom coord)))) (pivot : Fin 2) :
    let P := MvPolynomial (Option (Fin 2)) k
    let F : P →+* Polynomial (A i) := originalFirstPrebaseCoordinateCoeff coord
    let x : P := MvPolynomial.X (some pivot)
    let K : Ideal P := Ideal.span (MvPolynomial.X '' (Set.univ : Set (Option (Fin 2))))
    let hx : x ∈ K := Ideal.subset_span ⟨some pivot, Set.mem_univ _, rfl⟩
    let he : K.map F = Jb i := actual_original_first_prebase_local_center_is_coordinate_extension
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
      (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer
    let hX : F x ∈ Jb i := he ▸ Ideal.mem_map_of_mem F hx
    let H := Hi i hX
    let c : Polynomial (A i) →+* H := algebraMap (Polynomial (A i)) H
    let sub : P →+* P := (TauCeti.coordinateBlowupSubst (R := k)
      (Set.univ : Set (Option (Fin 2))) (some pivot)).toRingHom
    let d : FixedTensorCoordinateChart F c sub := originalFirstPrebaseActualAxisChartBundle
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
      (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer hEtale pivot
    let I₀ : Ideal P := Ideal.span ({x * MvPolynomial.X none} : Set P)
    let Jτ : Ideal H := Ideal.span ({c Polynomial.X} : Set H)
    let cut : FixedEtaleQuotientChart d.η I₀ Jτ := originalFirstPrebaseActualCrossingBundle
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
      (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer hEtale pivot
    let κ : k →+* P ⧸ I₀ := (Ideal.Quotient.mk I₀).comp MvPolynomial.C
    FixedCrossingInsideFirstFibre Pu (parameterZero (k := k)) (std i hX) κ cut := by
  intro P F x K hx he hX H c sub d I₀ Jτ cut κ
  let z := parameterZero (k := k)
  let q : H →+* H ⧸ Jτ := Ideal.Quotient.mk Jτ
  let q₀ : P →+* P ⧸ I₀ := Ideal.Quotient.mk I₀
  let a : Polynomial k →+* H := c.comp (Polynomial.mapRingHom (algebraMap k (A i)))
  let g : k →+* H ⧸ Jτ := q.comp (a.comp Polynomial.C)
  have Hopen : ∃ l : Spec (CommRingCat.of (H ⧸ Jτ)) ⟶ pullback Pu z,
      IsPullback (Spec.map (CommRingCat.ofHom q)) l (std i hX) (pullback.fst Pu z) ∧
      IsOpenImmersion l ∧ l ≫ pullback.snd Pu z = Spec.map (CommRingCat.ofHom g) :=
    actual_original_first_standard_rees_zero_chart_open
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i hX
  have hη : c.comp F = d.η.comp sub := fixed_spec_square_ring_comp F c sub d.η d.cartesian.w
  have hθ : q.comp d.η = cut.θ.comp q₀ := fixed_spec_square_ring_comp d.η q q₀ cut.θ cut.cartesian.w
  have hConst (b : k) : d.η (MvPolynomial.C b) = a (Polynomial.C b) := by
    have hsub : sub (MvPolynomial.C b) = MvPolynomial.C b := by
      change (TauCeti.coordinateBlowupSubst (R := k)
        (Set.univ : Set (Option (Fin 2))) (some pivot)) (algebraMap k P b) = algebraMap k P b
      exact AlgHom.commutes _ b
    have hF : F (MvPolynomial.C b) = Polynomial.C (algebraMap k (A i) b) := by
      change Polynomial.map (AlgHom.toRingHom coord)
        (MvPolynomial.optionEquivLeft k (Fin 2) (MvPolynomial.C b)) =
        Polynomial.C (algebraMap k (A i) b)
      rw [MvPolynomial.optionEquivLeft_C, Polynomial.map_C]
      exact congrArg (fun y : A i => Polynomial.C y) (AlgHom.commutes coord b)
    have hC : a (Polynomial.C b) = c (Polynomial.C (algebraMap k (A i) b)) := by
      change c (Polynomial.map (algebraMap k (A i)) (Polynomial.C b)) = _
      rw [Polynomial.map_C]
    have hb : c (F (MvPolynomial.C b)) = d.η (sub (MvPolynomial.C b)) :=
      RingHom.congr_fun hη (MvPolynomial.C b)
    exact (congrArg d.η hsub).symm.trans
      (hb.symm.trans ((congrArg c hF).trans hC.symm))
  have hScalars : g = cut.θ.comp κ := by
    apply RingHom.ext
    intro b
    change q (a (Polynomial.C b)) = cut.θ (q₀ (MvPolynomial.C b))
    exact (congrArg q (hConst b).symm).trans (RingHom.congr_fun hθ (MvPolynomial.C b))
  have hGround : Spec.map (CommRingCat.ofHom g) =
      Spec.map (CommRingCat.ofHom cut.θ) ≫ Spec.map (CommRingCat.ofHom κ) := by
    rw [hScalars]
    simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let l := Classical.choose Hopen
  have hl := Classical.choose_spec Hopen
  exact ⟨l, hl.1, hl.2.1, hl.2.2.trans hGround⟩

end
end BiranII.OriginalFirstPrebaseActualCrossingInOriginalFibre
