import EPIOneMarkedReesPrincipalBaseChange

/-! The second actual affine Rees arm, over base D(v).
The projection, ideal, shifted coordinates, and both Proj charts are the
installed one-mark model. No projective marking or second base arm is used. -/

open AlgebraicGeometry CategoryTheory HomogeneousLocalization TopologicalSpace
open scoped AlgebraicGeometry

namespace EPIOneMarkedRees.IdealSections.Principal
open EPIOneMarkedRees.Overlap
noncomputable section
variable {K : Type*} [Field K]

/-- The actual left chart reads the shifted vertical coefficient as the
shifted horizontal coefficient times the original left-hand ratio. -/
theorem left_native_v_eq_u_mul_ratio (p : K × K) :
    nativeCoeff p 0 (markedGenerator p 1) =
      nativeCoeff p 0 (markedGenerator p 0) * leftRatio p := by
  let : Algebra (R K) (NativeChart p 0) :=
    HomogeneousLocalization.algebra (actualGrading p) (Submonoid.powers (degreeOne p 0))
  let e : NativeChart p 0 ≃ₐ[R K] AffineChart p 0 := chartEquiv p 0
  let v := markedGenerator p 1
  let u := markedGenerator p 0
  have hcChart (a : R K) : e (nativeCoeff p 0 a) = algebraMap (R K) (AffineChart p 0) a := by
    change e (algebraMap (R K) (NativeChart p 0) a) = algebraMap (R K) (AffineChart p 0) a
    exact AlgEquiv.commutes (R := R K) (A₁ := NativeChart p 0) (A₂ := AffineChart p 0) e a
  have hc (a : R K) :
      (e (nativeCoeff p 0 a) : Localization.Away u) =
        algebraMap (R K) (Localization.Away u) a :=
    (congrArg (fun b : AffineChart p 0 => (b : Localization.Away u)) (hcChart a)).trans rfl
  have hr : (e (leftRatio p) : Localization.Away u) = TauCeti.Localization.divBy v u :=
    leftRatio_read p
  change nativeCoeff p 0 v = nativeCoeff p 0 u * leftRatio p
  apply e.injective
  rw [map_mul]
  apply Subtype.ext
  change (e (nativeCoeff p 0 v) : Localization.Away u) =
    (e (nativeCoeff p 0 u) : Localization.Away u) * (e (leftRatio p) : Localization.Away u)
  rw [hc v, hc u, hr]
  exact (TauCeti.Localization.algebraMap_mul_divBy (S := Localization.Away u) v u).symm

/-- The nonvanishing locus of the original ratio on the left chart is
the actual common open, not a new point-set identification. -/
theorem left_ratio_basicOpen_eq_overlap (p : K × K) :
    (ReesScheme p).basicOpen (chartSectionsHom p 0 (leftRatio p)) = overlapOpen p := by
  let G := actualGrading p
  let u := degreeOne p 0
  let v := degreeOne p 1
  have hu : u ∈ G 1 := degreeOne_mem p 0
  have hv : v ∈ G 1 := degreeOne_mem p 1
  have hv1 : v ^ (1 : ℕ) ∈ G ((1 : ℕ) • (1 : ℕ)) := SetLike.pow_mem_graded 1 hv
  change (Proj G).basicOpen (Proj.awayToSection G u (Away.mk G hu 1 (v ^ (1 : ℕ)) hv1)) =
    Proj.basicOpen G (u * v)
  have hprod : u * v ^ (1 : ℕ) = u * v := congrArg (fun z => u * z) (pow_one v)
  exact (Proj.basicOpen_awayToSection_mk (𝒜 := G) hu 1 (v ^ (1 : ℕ)) hv1).trans
    (congrArg (Proj.basicOpen G) hprod)

/-- The left-hand slice over D(v) already lies in the original right chart. -/
theorem left_v_slice_le_right (p : K × K) :
    chartSlice p 0 (markedGenerator p 1) ≤ chartOpen p 1 := by
  let Y := ReesScheme p
  let a : Γ(Y, chartOpen p 0) := chartSectionsHom p 0 (nativeCoeff p 0 (markedGenerator p 1))
  let b : Γ(Y, chartOpen p 0) := chartSectionsHom p 0 (nativeCoeff p 0 (markedGenerator p 0))
  let s : Γ(Y, chartOpen p 0) := chartSectionsHom p 0 (leftRatio p)
  have hmul : a = b * s :=
    (congrArg (fun z : NativeChart p 0 => chartSectionsHom p 0 z)
      (left_native_v_eq_u_mul_ratio p)).trans ((chartSectionsHom p 0).hom.map_mul _ _)
  have he : Y.basicOpen a = Y.basicOpen b ⊓ Y.basicOpen s :=
    (congrArg (fun z : Γ(Y, chartOpen p 0) => Y.basicOpen z) hmul).trans
      (Scheme.basicOpen_mul Y b s)
  have hs : Y.basicOpen s ≤ chartOpen p 1 :=
    (left_ratio_basicOpen_eq_overlap p).trans_le (overlapLERight p)
  exact (chartSlice_eq_basicOpen p 0 (markedGenerator p 1)).trans_le
    (he.trans_le (inf_le_right.trans hs))

/-- The whole inverse image of the distinguished base principal open
is the right chart slice of the actual projection. -/
theorem v_preimage_eq_right_slice (p : K × K) :
    principalPreimage p (markedGenerator p 1) = chartSlice p 1 (markedGenerator p 1) := by
  have hcharts : (⨆ i : Fin 2, chartSlice p i (markedGenerator p 1)) ≤ chartOpen p 1 := by
    apply iSup_le
    intro i
    fin_cases i
    · exact left_v_slice_le_right p
    · exact inf_le_left
  have hle : principalPreimage p (markedGenerator p 1) ≤ chartOpen p 1 :=
    ((principal_two_chart_cover p (markedGenerator p 1)).symm).trans_le hcharts
  change principalPreimage p (markedGenerator p 1) =
    chartOpen p 1 ⊓ principalPreimage p (markedGenerator p 1)
  exact le_antisymm (le_inf hle le_rfl) inf_le_right

end
end EPIOneMarkedRees.IdealSections.Principal
