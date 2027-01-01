import BiranIIProjAwayLiteralWeightMaps
import BiranIINativeProjWeightedFrameCompatibility
import BiranIINativeProjWeightedChartReadback
import BiranIIOriginalFirstNativeReesOverlapRatios

/-! Read the two restrictions of an actual global twisting section in
the same native graph Rees rings; their coefficient equality uses the
literal overlap maps and the original pivot ratio. -/
namespace BiranII.SecondGraphNativeGlobalWeightedCompatibility
open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open BiranII.ProjAwayLiteralWeightMaps
open EPI.ProjSignedHomogeneousShift
open BiranII.NativeProjWeightedFrameCompatibility BiranII.NativeProjWeightedChartReadback
open BiranII.OriginalFirstNativeReesOverlapRatios
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {R : Type u} [CommRing R]

theorem native_graph_global_weighted_coefficients_compatible
    (J : Ideal R) {a b : R} (ha : a ∈ J) (hb : b ∈ J) (n : ℕ)
    (s : Γ(Proj.twistingSheaf (reesAlgebra.grade J) (n : ℤ), ⊤)) :
    let G := reesAlgebra.grade J
    let f := reesAlgebra.monomialDegreeOne ha
    let g := reesAlgebra.monomialDegreeOne hb
    let hf : f ∈ G 1 := reesAlgebra.monomialDegreeOne_mem_grade ha
    let hg : g ∈ G 1 := reesAlgebra.monomialDegreeOne_mem_grade hb
    let L : Away G f →+* Away G (f * g) := awayMap G hg rfl
    let M : Away G g →+* Away G (f * g) := awayMap G hf (mul_comm f g)
    let T := Proj.twistingSheaf G (n : ℤ)
    let u := nativeTwistChartCoeff G hf (n : ℤ) (T.presheaf.map (Proj.basicOpen G f).leTop.op s)
    let v := nativeTwistChartCoeff G hg (n : ℤ) (T.presheaf.map (Proj.basicOpen G g).leTop.op s)
    L u = (L (firstNativeReesRatio J ha hb)) ^ n * M v := by
  intro G f g hf hg L M T u v
  let U := Proj.basicOpen G f
  let W := Proj.basicOpen G g
  let V := Proj.basicOpen G (f*g)
  let hF : V ≤ U := Proj.basicOpen_mono G f (f*g) ⟨g,rfl⟩
  let hG : V ≤ W := Proj.basicOpen_mono G g (f*g) ⟨f,mul_comm f g⟩
  let iF : V ⟶ U := homOfLE hF
  let iG : V ⟶ W := homOfLE hG
  let eF := Proj.awayToSection G f
  let eG := Proj.awayToSection G g
  let eV := Proj.awayToSection G (f*g)
  let cF := (Proj G).presheaf.map iF.op
  let cG := (Proj G).presheaf.map iG.op
  let wF := Proj.twistingSheaf.epiThinChartGenerator (n : ℤ) f hf U le_rfl
  let wG := Proj.twistingSheaf.epiThinChartGenerator (n : ℤ) g hg W le_rfl
  have hF' : (eF u) • wF = T.presheaf.map U.leTop.op s :=
    native_twist_chart_coeff_frame G hf (n : ℤ) (T.presheaf.map U.leTop.op s)
  have hG' : (eG v) • wG = T.presheaf.map W.leTop.op s :=
    native_twist_chart_coeff_frame G hg (n : ℤ) (T.presheaf.map W.leTop.op s)
  have H : T.presheaf.map iF.op ((eF u) • wF) =
      T.presheaf.map iG.op ((eG v) • wG) := by
    rw [hF', hG']
    apply Proj.twistingSheaf.ext
    intro x
    rfl
  have hc : cF (eF u) = (signedOrderedRatio G hf hg V hF) ^ n * cG (eG v) :=
    native_actual_twist_coefficient_compatibility G hf hg V hF hG n (eF u) (eG v) H
  have hL (x : Away G f) : eV (L x) = cF (eF x) :=
    literal_proj_away_product_restriction G f g (f*g) hg rfl x
  have hR (x : Away G g) : eV (M x) = cG (eG x) :=
    literal_proj_away_product_restriction G g f (f*g) hf (mul_comm f g) x
  have hρ : cF (eF (firstNativeReesRatio J ha hb)) = signedOrderedRatio G hf hg V hF := rfl
  have hfg : f * g ∈ G (1+1) := SetLike.mul_mem_graded hf hg
  apply nativeProjAwayToSection_injective G hfg (by decide : 0 < 1+1)
  let q : Away G (f * g) := L (firstNativeReesRatio J ha hb)
  have hq : eV q = signedOrderedRatio G hf hg V hF :=
    (hL (firstNativeReesRatio J ha hb)).trans hρ
  have hp : eV (q ^ n * M v) =
      (signedOrderedRatio G hf hg V hF) ^ n * cG (eG v) :=
    (bundled_ring_map_weighted_product eV q (M v) n).trans
      (congrArg₂ (fun a b : Γ(Proj G,V) => a ^ n * b) hq (hR v))
  exact (hL u).trans (hc.trans hp.symm)

end
end BiranII.SecondGraphNativeGlobalWeightedCompatibility
