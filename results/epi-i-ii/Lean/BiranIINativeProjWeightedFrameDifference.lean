import EPIProjSignedNativeChartRatioTransition

/-! Native section transport on actual Proj opens. The coefficient
surjectivity hypothesis is discharged by the literal Away restrictions
and exact `basicOpenIsoAway`, separately from this sheaf calculation. -/
namespace BiranII.NativeProjWeightedFrameDifference
open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ → σ) [GradedRing G]

private theorem native_frame_res_smul {f : A} (hf : f ∈ G 1) (n : ℕ)
    (U V : (Proj G).Opens) (hU : U ≤ Proj.basicOpen G f) (i : V ⟶ U)
    (a : Γ(Proj G, U)) :
    (Proj.twistingSheaf G (n : ℤ)).presheaf.map i.op
        (a • Proj.twistingSheaf.epiThinChartGenerator (n : ℤ) f hf U hU) =
      ((Proj G).presheaf.map i.op a) •
        Proj.twistingSheaf.epiThinChartGenerator (n : ℤ) f hf V (i.le.trans hU) := by
  apply Proj.twistingSheaf.ext
  intro x
  rfl

theorem native_weighted_proj_frame_difference_surjective
    {f g : A} (hf : f ∈ G 1) (hg : g ∈ G 1)
    (V : (Proj G).Opens) (hF : V ≤ Proj.basicOpen G f) (hG : V ≤ Proj.basicOpen G g)
    (n : ℕ)
    (hδ : Function.Surjective (fun p :
        Γ(Proj G, Proj.basicOpen G f) × Γ(Proj G, Proj.basicOpen G g) =>
      (Proj G).presheaf.map (homOfLE hF).op p.1 -
        (signedOrderedRatio G hf hg V hF) ^ n *
          (Proj G).presheaf.map (homOfLE hG).op p.2)) :
    Function.Surjective (fun p :
        Γ(Proj.twistingSheaf G (n : ℤ), Proj.basicOpen G f) ×
          Γ(Proj.twistingSheaf G (n : ℤ), Proj.basicOpen G g) =>
      (Proj.twistingSheaf G (n : ℤ)).presheaf.map (homOfLE hF).op p.1 -
        (Proj.twistingSheaf G (n : ℤ)).presheaf.map (homOfLE hG).op p.2) := by
  intro s
  let U := Proj.basicOpen G f
  let W := Proj.basicOpen G g
  let M := Proj.twistingSheaf G (n : ℤ)
  let eV := Proj.twistingSheaf.epiThinChartSectionsLinearEquiv (n : ℤ) f hf V hF
  let zV := Proj.twistingSheaf.epiThinChartGenerator (n : ℤ) f hf V hF
  let wV := Proj.twistingSheaf.epiThinChartGenerator (n : ℤ) g hg V hG
  let zU := Proj.twistingSheaf.epiThinChartGenerator (n : ℤ) f hf U le_rfl
  let wW := Proj.twistingSheaf.epiThinChartGenerator (n : ℤ) g hg W le_rfl
  let l : V ⟶ U := homOfLE hF
  let r : V ⟶ W := homOfLE hG
  let ratio := signedOrderedRatio G hf hg V hF
  obtain ⟨c, hs⟩ := eV.surjective s
  have hs' : c • zV = s := hs
  obtain ⟨p, hp⟩ := hδ c
  let a : Γ(Proj G,U) := p.1
  let b : Γ(Proj G,W) := p.2
  have hcoeff : (Proj G).presheaf.map l.op a - ratio ^ n *
      (Proj G).presheaf.map r.op b = c := hp
  have hl : M.presheaf.map l.op (a • zU) = ((Proj G).presheaf.map l.op a) • zV :=
    native_frame_res_smul G hf n U V le_rfl l a
  have hr : M.presheaf.map r.op (b • wW) = ((Proj G).presheaf.map r.op b) • wV :=
    native_frame_res_smul G hg n W V le_rfl r b
  have ht : wV = ratio ^ n • zV := by
    simpa only [Int.toNat_natCast, Int.toNat_neg_natCast, pow_zero, mul_one] using
      signedNativeChartGenerator_reciprocal_transition G hf hg V hF hG (n : ℤ)
  refine ⟨(a • zU, b • wW), ?_⟩
  change M.presheaf.map l.op (a • zU) - M.presheaf.map r.op (b • wW) = s
  rw [hl, hr, ht, ← mul_smul, mul_comm ((Proj G).presheaf.map r.op b) (ratio ^ n),
    ← sub_smul, hcoeff]
  exact hs'

end
end BiranII.NativeProjWeightedFrameDifference
