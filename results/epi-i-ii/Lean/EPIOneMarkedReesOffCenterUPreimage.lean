import EPIOneMarkedReesPrincipalBaseChange

/-! One original affine Rees arm over the distinguished base D(u).
The projection, ideal, shifted coordinates, and both Proj charts are the
installed one-mark model. No projective marking or second base arm is used. -/

open AlgebraicGeometry CategoryTheory HomogeneousLocalization TopologicalSpace
open scoped AlgebraicGeometry

namespace EPIOneMarkedRees.IdealSections.Principal
open EPIOneMarkedRees.Overlap
noncomputable section
variable {K : Type*} [Field K]

/-- The actual right chart reads the shifted horizontal coefficient as the
shifted vertical coefficient times the original right-hand ratio. -/
theorem right_native_u_eq_v_mul_ratio (p : K × K) :
    nativeCoeff p 1 (markedGenerator p 0) =
      nativeCoeff p 1 (markedGenerator p 1) * rightRatio p := by
  let : Algebra (R K) (NativeChart p 1) :=
    HomogeneousLocalization.algebra (actualGrading p) (Submonoid.powers (degreeOne p 1))
  let e : NativeChart p 1 ≃ₐ[R K] AffineChart p 1 := chartEquiv p 1
  let u := markedGenerator p 0
  let v := markedGenerator p 1
  have hcChart (a : R K) : e (nativeCoeff p 1 a) = algebraMap (R K) (AffineChart p 1) a := by
    change e (algebraMap (R K) (NativeChart p 1) a) = algebraMap (R K) (AffineChart p 1) a
    exact AlgEquiv.commutes (R := R K) (A₁ := NativeChart p 1) (A₂ := AffineChart p 1) e a
  have hc (a : R K) :
      (e (nativeCoeff p 1 a) : Localization.Away v) =
        algebraMap (R K) (Localization.Away v) a :=
    (congrArg (fun b : AffineChart p 1 => (b : Localization.Away v)) (hcChart a)).trans rfl
  have hr : (e (rightRatio p) : Localization.Away v) = TauCeti.Localization.divBy u v :=
    rightRatio_read p
  change nativeCoeff p 1 u = nativeCoeff p 1 v * rightRatio p
  apply e.injective
  rw [map_mul]
  apply Subtype.ext
  change (e (nativeCoeff p 1 u) : Localization.Away v) =
    (e (nativeCoeff p 1 v) : Localization.Away v) * (e (rightRatio p) : Localization.Away v)
  rw [hc u, hc v, hr]
  exact (TauCeti.Localization.algebraMap_mul_divBy (S := Localization.Away v) u v).symm

/-- The nonvanishing locus of the original ratio on the right chart is
the actual common open, not a new point-set identification. -/
theorem right_ratio_basicOpen_eq_overlap (p : K × K) :
    (ReesScheme p).basicOpen (chartSectionsHom p 1 (rightRatio p)) = overlapOpen p := by
  let G := actualGrading p
  let u := degreeOne p 0
  let v := degreeOne p 1
  have hu : u ∈ G 1 := degreeOne_mem p 0
  have hv : v ∈ G 1 := degreeOne_mem p 1
  have hu1 : u ^ (1 : ℕ) ∈ G ((1 : ℕ) • (1 : ℕ)) := SetLike.pow_mem_graded 1 hu
  change (Proj G).basicOpen (Proj.awayToSection G v (Away.mk G hv 1 (u ^ (1 : ℕ)) hu1)) =
    Proj.basicOpen G (u * v)
  have hprod : v * u ^ (1 : ℕ) = u * v := (congrArg (fun z => v * z) (pow_one u)).trans (mul_comm v u)
  exact (Proj.basicOpen_awayToSection_mk (𝒜 := G) hv 1 (u ^ (1 : ℕ)) hu1).trans
    (congrArg (Proj.basicOpen G) hprod)

/-- The right-hand slice over D(u) already lies in the original left chart. -/
theorem right_u_slice_le_left (p : K × K) :
    chartSlice p 1 (markedGenerator p 0) ≤ chartOpen p 0 := by
  let Y := ReesScheme p
  let a : Γ(Y, chartOpen p 1) := chartSectionsHom p 1 (nativeCoeff p 1 (markedGenerator p 0))
  let b : Γ(Y, chartOpen p 1) := chartSectionsHom p 1 (nativeCoeff p 1 (markedGenerator p 1))
  let s : Γ(Y, chartOpen p 1) := chartSectionsHom p 1 (rightRatio p)
  have hmul : a = b * s :=
    (congrArg (fun z : NativeChart p 1 => chartSectionsHom p 1 z)
      (right_native_u_eq_v_mul_ratio p)).trans ((chartSectionsHom p 1).hom.map_mul _ _)
  have he : Y.basicOpen a = Y.basicOpen b ⊓ Y.basicOpen s :=
    (congrArg (fun z : Γ(Y, chartOpen p 1) => Y.basicOpen z) hmul).trans
      (Scheme.basicOpen_mul Y b s)
  have hs : Y.basicOpen s ≤ chartOpen p 0 :=
    (right_ratio_basicOpen_eq_overlap p).trans_le (overlapLELeft p)
  exact (chartSlice_eq_basicOpen p 1 (markedGenerator p 0)).trans_le
    (he.trans_le (inf_le_right.trans hs))

/-- The whole inverse image of the distinguished base principal open
is the left chart slice of the actual projection. -/
theorem u_preimage_eq_left_slice (p : K × K) :
    principalPreimage p (markedGenerator p 0) = chartSlice p 0 (markedGenerator p 0) := by
  have hcharts : (⨆ i : Fin 2, chartSlice p i (markedGenerator p 0)) ≤ chartOpen p 0 := by
    apply iSup_le
    intro i
    fin_cases i
    · exact inf_le_left
    · exact right_u_slice_le_left p
  have hle : principalPreimage p (markedGenerator p 0) ≤ chartOpen p 0 :=
    ((principal_two_chart_cover p (markedGenerator p 0)).symm).trans_le hcharts
  change principalPreimage p (markedGenerator p 0) =
    chartOpen p 0 ⊓ principalPreimage p (markedGenerator p 0)
  exact le_antisymm (le_inf hle le_rfl) inf_le_right

end
end EPIOneMarkedRees.IdealSections.Principal
