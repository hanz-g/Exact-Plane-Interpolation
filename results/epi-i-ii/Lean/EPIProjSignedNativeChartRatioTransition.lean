import EPIProjSignedHomogeneousShiftPower

/-! The genuine signed thin chart frame changes by the actual graded
coordinate ratio to the signed degree. The two reciprocal fractions
are taken on the same intersection, with its real unit. -/
noncomputable section
namespace EPI.ProjSignedHomogeneousShift
open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open scoped AlgebraicGeometry
universe u v
variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ → σ) [GradedRing G]

abbrev signedOrderedRatio {f g : A} (hf : f ∈ G 1) (hg : g ∈ G 1)
    (V : (Proj G).Opens) (hV : V ≤ Proj.basicOpen G f) : Γ(Proj G,V) :=
  (Proj G).presheaf.map (homOfLE hV).op
    (Proj.awayToSection G f (Away.mk G hf 1 g (by simpa only [one_nsmul] using hg)))

private theorem ratioValue {f g : A} (hf : f ∈ G 1) (hg : g ∈ G 1)
    (V : (Proj G).Opens) (hV : V ≤ Proj.basicOpen G f) (x : V) :
    ((signedOrderedRatio G hf hg V hV).val x).val =
      Localization.mk g ⟨f,hV x.property⟩ := by
  simpa only [pow_one] using signedHomogeneousChartCoeff_value G g hg hf V hV x

theorem signedNativeChartGenerator_reciprocal_transition {f g : A}
    (hf : f ∈ G 1) (hg : g ∈ G 1)
    (V : (Proj G).Opens) (hF : V ≤ Proj.basicOpen G f) (hG : V ≤ Proj.basicOpen G g)
    (n : ℤ) :
    Proj.twistingSheaf.epiThinChartGenerator n g hg V hG =
      ((signedOrderedRatio G hf hg V hF)^n.toNat *
        (signedOrderedRatio G hg hf V hG)^(-n).toNat) •
      Proj.twistingSheaf.epiThinChartGenerator n f hf V hF := by
  let a := signedOrderedRatio G hf hg V hF
  let b := signedOrderedRatio G hg hf V hG
  apply Proj.twistingSheaf.ext
  intro x
  let _ := x.val.isPrime
  let f₀ : x.val.asHomogeneousIdeal.toIdeal.primeCompl := ⟨f,hF x.property⟩
  let g₀ : x.val.asHomogeneousIdeal.toIdeal.primeCompl := ⟨g,hG x.property⟩
  have ha : (a.val x).val = Localization.mk g f₀ := ratioValue G hf hg V hF x
  have hb : (b.val x).val = Localization.mk f g₀ := ratioValue G hg hf V hG x
  have ha' : (((a^n.toNat).val x).val) = (Localization.mk g f₀)^n.toNat :=
    (congrArg (fun y => y.val) (Proj.pow_apply G a x n.toNat)).trans
      ((HomogeneousLocalization.val_pow _ _).trans (congrArg (fun y => y^n.toNat) ha))
  have hb' : (((b^(-n).toNat).val x).val) = (Localization.mk f g₀)^(-n).toNat :=
    (congrArg (fun y => y.val) (Proj.pow_apply G b x (-n).toNat)).trans
      ((HomogeneousLocalization.val_pow _ _).trans (congrArg (fun y => y^(-n).toNat) hb))
  have hRatio : (((a^n.toNat*b^(-n).toNat).val x).val) =
      (Localization.mk g f₀)^n.toNat * (Localization.mk f g₀)^(-n).toNat := by
    exact (congrArg HomogeneousLocalization.val
      (Proj.mul_apply G (a^n.toNat) (b^(-n).toNat) x)).trans
      ((HomogeneousLocalization.val_mul _ _).trans (congrArg₂ (·*·) ha' hb'))
  change _ = ((a^n.toNat*b^(-n).toNat) • Proj.twistingSheaf.epiThinChartGenerator n f hf V hF).val x
  rw [Proj.twistingSheaf.smul_apply,hRatio,
    Proj.twistingSheaf.epiThinChartGenerator_apply,Proj.twistingSheaf.epiThinChartGenerator_apply,
    Localization.mk_pow,Localization.mk_pow,Localization.mk_mul,Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  change (f^n.toNat * g^(-n).toNat * f^(-n).toNat) * g^n.toNat =
    g^(-n).toNat * (g^n.toNat * f^(-n).toNat * f^n.toNat)
  ac_rfl

private theorem signed_unit_split {R : Type u} [CommRing R] (u : Rˣ) (n : ℤ) :
    (↑(u^n) : R) = (↑u : R)^n.toNat * (↑(u⁻¹) : R)^(-n).toNat := by
  have h : (n.toNat : ℤ) - ((-n).toNat : ℤ) = n := Int.toNat_sub_toNat_neg n
  have e : u^n = u^n.toNat * (u⁻¹)^(-n).toNat := by
    calc
      _ = u ^ ((n.toNat : ℤ) - ((-n).toNat : ℤ)) := congrArg (fun z : ℤ => u^z) h.symm
      _ = _ := by rw [zpow_sub,zpow_natCast,zpow_natCast,inv_pow]
  exact (congrArg (fun z : Rˣ => (↑z : R)) e).trans (by
    simp only [Units.val_mul,Units.val_pow_eq_pow_val])

theorem signedNativeChartGenerator_transition_by_actual_unit {f g : A}
    (hf : f ∈ G 1) (hg : g ∈ G 1)
    (V : (Proj G).Opens) (hF : V ≤ Proj.basicOpen G f) (hG : V ≤ Proj.basicOpen G g)
    (u : (Γ(Proj G,V))ˣ)
    (hu : (↑u : Γ(Proj G,V)) = signedOrderedRatio G hf hg V hF)
    (hui : (↑(u⁻¹) : Γ(Proj G,V)) = signedOrderedRatio G hg hf V hG)
    (n : ℤ) :
    Proj.twistingSheaf.epiThinChartGenerator n g hg V hG =
      (↑(u^n) : Γ(Proj G,V)) • Proj.twistingSheaf.epiThinChartGenerator n f hf V hF := by
  have hc : (↑(u^n) : Γ(Proj G,V)) =
      (signedOrderedRatio G hf hg V hF)^n.toNat*(signedOrderedRatio G hg hf V hG)^(-n).toNat :=
    (signed_unit_split u n).trans (by rw [hu,hui])
  exact (signedNativeChartGenerator_reciprocal_transition G hf hg V hF hG n).trans
    (congrArg (fun z : Γ(Proj G,V) => z • Proj.twistingSheaf.epiThinChartGenerator n f hf V hF) hc.symm)

end EPI.ProjSignedHomogeneousShift
