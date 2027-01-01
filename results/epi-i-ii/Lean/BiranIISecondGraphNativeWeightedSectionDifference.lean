import BiranIIProjAwayLiteralWeightMaps
import BiranIISecondGraphNativeWeightedAwayDifference
import BiranIINativeProjWeightedFrameDifference

/-! Read the native positive twist difference on its genuine two graph
Rees chart opens by the actual section maps, not by an arbitrary
isomorphic Laurent model. This establishes local Čech surjectivity;
derived H¹ requires the independent affine acyclicity comparison. -/
namespace BiranII.SecondGraphNativeWeightedSectionDifference
open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open BiranII.ProjAwayLiteralWeightMaps
open BiranII.OriginalFirstNativeReesOverlapRatios
open BiranII.SecondGraphNativeWeightedAwayDifference BiranII.NativeProjWeightedFrameDifference
open EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

variable {R : Type u} [CommRing R]

theorem native_second_graph_weighted_ring_section_difference
    (J : Ideal R) {a b : R} (ha : a ∈ J) (hb : b ∈ J)
    (hJ : Ideal.span ({a, b} : Set R) = J) (n : ℕ) :
    let f : reesAlgebra J := reesAlgebra.monomialDegreeOne ha
    let g : reesAlgebra J := reesAlgebra.monomialDegreeOne hb
    let G := reesAlgebra.grade J
    let V := Proj.basicOpen G (f * g)
    let hf : f ∈ G 1 := reesAlgebra.monomialDegreeOne_mem_grade ha
    let hg : g ∈ G 1 := reesAlgebra.monomialDegreeOne_mem_grade hb
    let hF : V ≤ Proj.basicOpen G f := Proj.basicOpen_mono G _ _ ⟨g,rfl⟩
    let hG : V ≤ Proj.basicOpen G g := Proj.basicOpen_mono G _ _ ⟨f,mul_comm f g⟩
    Function.Surjective (fun p : Γ(Proj G, Proj.basicOpen G f) × Γ(Proj G, Proj.basicOpen G g) =>
      (Proj G).presheaf.map (homOfLE hF).op p.1 -
        (signedOrderedRatio G hf hg V hF) ^ n * (Proj G).presheaf.map (homOfLE hG).op p.2) := by
  intro f g G V hf hg hF hG s
  let l : Away G f →+* Away G (f * g) := awayMap G hg rfl
  let r : Away G g →+* Away G (f * g) := awayMap G hf (mul_comm f g)
  let eF := Proj.awayToSection G f
  let eG := Proj.awayToSection G g
  let e := Proj.awayToSection G (f * g)
  let cF := (Proj G).presheaf.map (homOfLE hF).op
  let cG := (Proj G).presheaf.map (homOfLE hG).op
  let ratio : Away G f := firstNativeReesRatio J ha hb
  have hfg : f * g ∈ G (1 + 1) := SetLike.mul_mem_graded hf hg
  let isoV := Proj.basicOpenIsoAway G (f * g) hfg (by decide : 0 < 1 + 1)
  let z : Away G (f * g) := isoV.inv s
  have hz : e z = s := by
    have h := ConcreteCategory.congr_hom isoV.inv_hom_id s
    change isoV.hom z = s at h
    simpa only [isoV, Proj.basicOpenIsoAway_hom] using h
  have hL (x : Away G f) : e (l x) = cF (eF x) :=
    literal_proj_away_product_restriction G f g (f * g) hg rfl x
  have hR (x : Away G g) : e (r x) = cG (eG x) :=
    literal_proj_away_product_restriction G g f (f * g) hf (mul_comm f g) x
  have ht : cF (eF ratio) = signedOrderedRatio G hf hg V hF := rfl
  obtain ⟨p, hp⟩ := native_weighted_two_away_difference_surjective J ha hb hJ n z
  have hδ : l p.1 - (l ratio) ^ n * r p.2 = z := hp
  refine ⟨(eF p.1, eG p.2), ?_⟩
  change cF (eF p.1) - (signedOrderedRatio G hf hg V hF) ^ n * cG (eG p.2) = s
  have hmap : e (l p.1 - (l ratio) ^ n * r p.2) =
      cF (eF p.1) - (signedOrderedRatio G hf hg V hF) ^ n * cG (eG p.2) := by
    have hRho : e (l ratio) = signedOrderedRatio G hf hg V hF :=
      (hL ratio).trans ht
    calc
      e (l p.1 - (l ratio) ^ n * r p.2) =
          e (l p.1) - (e (l ratio)) ^ n * e (r p.2) :=
        bundled_ring_map_weighted_difference e (l p.1) (l ratio) (r p.2) n
      _ = _ := congrArg₂ (fun x y : Γ(Proj G, V) => x - y) (hL p.1)
        (congrArg₂ (fun x y : Γ(Proj G, V) => x ^ n * y) hRho (hR p.2))
  exact hmap.symm.trans ((congrArg (fun x : Away G (f * g) => e x) hδ).trans hz)

theorem native_second_graph_weighted_twist_section_difference
    (J : Ideal R) {a b : R} (ha : a ∈ J) (hb : b ∈ J)
    (hJ : Ideal.span ({a, b} : Set R) = J) (n : ℕ) :
    let f := reesAlgebra.monomialDegreeOne ha
    let g := reesAlgebra.monomialDegreeOne hb
    let G := reesAlgebra.grade J
    let V := Proj.basicOpen G (f * g)
    let M := Proj.twistingSheaf G (n : ℤ)
    let hF : V ≤ Proj.basicOpen G f := Proj.basicOpen_mono G _ _ ⟨g,rfl⟩
    let hG : V ≤ Proj.basicOpen G g := Proj.basicOpen_mono G _ _ ⟨f,mul_comm f g⟩
    Function.Surjective (fun p : Γ(M, Proj.basicOpen G f) × Γ(M, Proj.basicOpen G g) =>
      M.presheaf.map (homOfLE hF).op p.1 - M.presheaf.map (homOfLE hG).op p.2) := by
  intro f g G V M hF hG
  let hf : f ∈ G 1 := reesAlgebra.monomialDegreeOne_mem_grade ha
  let hg : g ∈ G 1 := reesAlgebra.monomialDegreeOne_mem_grade hb
  exact native_weighted_proj_frame_difference_surjective G hf hg V hF hG n
    (native_second_graph_weighted_ring_section_difference J ha hb hJ n)

end
end BiranII.SecondGraphNativeWeightedSectionDifference
