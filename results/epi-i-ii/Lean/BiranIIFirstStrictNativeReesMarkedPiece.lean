import BiranIIFirstStrictNativeReesProjChartIdeal
import BiranIIFiniteIdealSheafOpenCover

/-! Glue the genuine two surviving standard charts and the genuinely
empty parameter chart of the original first strict marked piece.
This comparison takes the literal closed ideal of that piece; its
three restrictions are supplied by the independently checked original
strict-surface image theorems. -/
namespace BiranII.FirstStrictNativeReesMarkedPiece
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HomogeneousLocalization Polynomial reesAlgebra
open BiranII.FirstStrictNativeReesRetraction BiranII.FirstStrictNativeReesDegreeKernel
open BiranII.FirstStrictNativeReesProjInclusion BiranII.FirstStrictNativeReesProjChartIdeal
open BiranII.FiniteIdealSheafOpenCover
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {A : Type u} [CommRing A]

private theorem strict_proj_empty_parameter_chart (m : Ideal A)
    (z : reesAlgebra (originalFirstStrictPolynomialCentre m))
    (hz : z ∈ grade (originalFirstStrictPolynomialCentre m) 1)
    (hf : originalFirstStrictReesSpecialize m z = 0) :
    (originalFirstStrictReesProjInclusion m).ker.comap
      (Proj.awayι (grade (originalFirstStrictPolynomialCentre m)) z hz Nat.one_pos) = ⊤ := by
  let G := grade (originalFirstStrictPolynomialCentre m)
  let j := originalFirstStrictReesProjInclusion m
  let β := Proj.awayι G z hz Nat.one_pos
  have hD : Disjoint (Set.range β) (Set.range j) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,hy⟩ := hy
    have hx' : x ∈ β.opensRange := hx
    change x ∈ (Proj.awayι G z hz Nat.one_pos).opensRange at hx'
    rw [Proj.opensRange_awayι] at hx'
    have hy' : y ∈ j ⁻¹ᵁ Proj.basicOpen G z := by
      change j y ∈ Proj.basicOpen G z
      exact hy.symm ▸ hx'
    change y ∈ (originalFirstStrictReesProjInclusion m) ⁻¹ᵁ
      Proj.basicOpen (grade (originalFirstStrictPolynomialCentre m)) z at hy'
    rw [actual_original_first_strict_rees_proj_chart_readback m z,hf,Proj.basicOpen_zero] at hy'
    exact hy'
  let _ : IsClosedImmersion j := actual_original_first_strict_rees_proj_closed m
  let _ : IsEmpty ↥(pullback β j) := Scheme.isEmpty_pullback_iff.mpr hD
  change j.ker.comap β = ⊤
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion j β]
  exact Scheme.ker_eq_top_of_isEmpty (pullback.fst β j)

theorem actual_original_first_strict_marked_piece_iso (m : Ideal A)
    (J' : Ideal (Polynomial A)) (hJ : J' = originalFirstStrictPolynomialCentre m)
    (s : Option (Fin 2) → Polynomial A) (hSpan : Ideal.span (Set.range s) = J')
    (hs : ∀ a, s a ∈ J') (hTau : s none = Polynomial.X)
    (hτ : (Polynomial.X : Polynomial A) ∈ J')
    (K : (Proj (grade J')).IdealSheafData)
    (hAxes : ∀ a : Fin 2,
      let G := grade J'
      let z := monomialDegreeOne (hs (some a))
      let hz := monomialDegreeOne_mem_grade (hs (some a))
      K.comap (Proj.awayι G z hz Nat.one_pos) =
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {
          Away.mk G hz 1 (monomialDegreeOne hτ)
            (by simpa using monomialDegreeOne_mem_grade hτ)})))).ker)
    (hEmpty : K.comap (Proj.awayι (grade J') (monomialDegreeOne (hs none))
      (monomialDegreeOne_mem_grade (hs none)) Nat.one_pos) = ⊤) :
    ∃ e : Proj (grade m) ≅ K.subscheme, e.hom ≫ K.subschemeι =
      originalFirstStrictReesProjInclusion m ≫
        (eqToIso (congrArg (fun J : Ideal (Polynomial A) => Proj (grade J)) hJ.symm)).hom := by
  classical
  subst J'
  let J := originalFirstStrictPolynomialCentre m
  let G := grade J
  let j := originalFirstStrictReesProjInclusion m
  let b (a : Option (Fin 2)) := monomialDegreeOne (hs a)
  let hb (a : Option (Fin 2)) : b a ∈ G 1 := monomialDegreeOne_mem_grade (hs a)
  let C := Proj.affineOpenCoverOfIrrelevantLESpan G b hb (fun _ => Nat.one_pos)
    (irrelevant_eq_span_monomialDegreeOne hSpan).le
  have hEq : K = j.ker := by
    apply idealSheaf_ext_of_openCover_comap C.openCover K j.ker
    intro a
    change K.comap (Proj.awayι G (b a) (hb a) Nat.one_pos) =
      j.ker.comap (Proj.awayι G (b a) (hb a) Nat.one_pos)
    cases a with
    | none =>
      have hz : b none = originalFirstStrictDegreeOneParameter m := by
        apply Subtype.ext
        change Polynomial.monomial 1 (s none) = Polynomial.monomial 1 Polynomial.X
        rw [hTau]
      have hf : originalFirstStrictReesSpecialize m (b none) = 0 :=
        (congrArg (originalFirstStrictReesSpecialize m) hz).trans
          (original_first_strict_degree_one_parameter_maps_zero m)
      exact hEmpty.trans (strict_proj_empty_parameter_chart m (b none) (hb none) hf).symm
    | some a =>
      have h := actual_original_first_strict_rees_proj_chart_ideal m (b (some a)) (hb (some a))
      exact (hAxes a).trans h.symm
  subst K
  let _ : IsClosedImmersion j := actual_original_first_strict_rees_proj_closed m
  refine ⟨asIso j.toImage,?_⟩
  change j.toImage ≫ j.imageι = j ≫ (eqToIso rfl).hom
  simp
end
end BiranII.FirstStrictNativeReesMarkedPiece
