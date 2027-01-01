import EPIPaperICommonMotionSliceCoordinates094

/-! I 2.6. Base change of the ordinary family charts along dual points. -/

namespace EPI.Incidence.PlaneMotion
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open EPI.Incidence.NormalDirections.Tangent
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open CategoryTheory.Limits
open scoped AlgebraicGeometry Classical
universe u
variable {X Y : Scheme.{u}}
open EPI.Incidence.NormalDirections
open TauCeti.AlgebraicGeometry
open EPI.ExtRow
open EPI.Incidence.NormalDirections.Nested
variable {Z : Scheme.{u}}
open EPI.ExtRow.Thickening
open IsLocalRing
variable {U : Scheme.{u}}

section
/-! Paper I, Proposition 2.6. Pull the relative blowup chart back along any tangent vector. -/
variable (K : Type u) [Field K] [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
  {r : X ⟶ Z} (G : Z ⟶ Y) {π : X ⟶ Y} (hg : r ≫ G = π)
  {ι : Type*} (E : ι → X.IdealSheafData) (a : axesOn E (baseForms K π))
  (i : ι) (y : (E i).subscheme) (p : PointChart K π E a i y)
  (u : Fin 2 → Γ(Z,⊤))

/-- Usual relative blowup chart, before any tangent direction is
chosen. The two displacements are functions on the family. -/
def incidence : Prop :=
  let x := (E i).subschemeι y
  let w := fun k => totalGerm r G hg x (p.w k) - scalarGerm (r x) (u k)
  ∃ T : Z.presheaf.stalk (r x), r.stalkMap x T = p.t ∧ w (p.σ 1) = T * w (p.σ 0)

variable [U.Over (Spec (.of K))] (j : X ⟶ U) (l : U ⟶ Z) (h : j ≫ l = r)
  (hg' : j ≫ l ≫ G = π) (e : Γ(U,⊤)) (c : Fin 2 → K)

include h in
theorem incidence_pullback
    (I : incidence K G hg E a i y p u)
    (d : ∀ k, let z := j ((E i).subschemeι y)
      scalarGerm z (l.appTop (u k)) =
        algebraMap K (U.presheaf.stalk z) (c k) * scalarGerm z e) :
    movingPoint K j (l ≫ G) hg' E a i y p e c := by
  obtain ⟨T,hT,w⟩ := I
  let x := (E i).subschemeι y
  refine ⟨totalGerm j l h x T,(totalGerm_restrict j l h x T).trans hT,?_⟩
  have H := congrArg (totalGerm j l h x) w
  rw [map_sub,map_mul,map_sub,totalGerm_comp j l G h hg hg',totalGerm_comp j l G h hg hg',
    totalGerm_scalar,totalGerm_scalar,d,d] at H
  exact H
end

section
/-! Paper I, Proposition 2.6. Unrestricted base coordinates away from the frame imply all translations. -/
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  [(Spec (.of R)).Over (Spec (.of (ResidueField R)))]
  (s : ResidueField R →+* R) (hs : Function.RightInverse s (residue R))
  (base : (Spec (.of R)) ↘ Spec (.of (ResidueField R)) = Spec.map (CommRingCat.ofHom s))
  [X.Over (Spec (.of (ResidueField R)))] [Y.Over (Spec (.of (ResidueField R)))]
  (p : Z ⟶ Spec (.of R)) {r : X ⟶ Z}
  (b : IsPullback r (X ↘ Spec (.of (ResidueField R))) p (closedPoint R))
  (G : Z ⟶ Y) {π : X ⟶ Y} (hg : r ≫ G = π)
  {ι : Type*} (E : ι → X.IdealSheafData) (a : axesOn E (baseForms (ResidueField R) π))
  (F : Option (Fin 3) ↪ ι) (u : ι → Fin 2 → maximalIdeal R)

/-- A chart presentation of the full marked slice. In addition to
the ordinary central charts, the total space has the relative
incidence equation with displacements pulled up from the marked
base. The free displacement coordinates are independent. -/
structure FixedSlice : Prop where
  coordinates : SliceParameters F u
  charts : ∀ (i : ι) (y : (E i).subscheme),
    ∃ P : PointChart (ResidueField R) π E a i y,
      incidence (ResidueField R) G hg E a i y P (fun k => baseEquation p (u i k))

include s hs base in
theorem slice_translations (H : FixedSlice p G hg E a F u) :
    hasTranslations (ResidueField R) (closedPoint R) p b G hg E a F := by
  intro d hd
  obtain ⟨v,hv⟩ := parameters_surjective F u H.coordinates d hd
  let K := ResidueField R
  let t := affinePoint s hs base v
  let j := inclusion K p t b
  let l := Limits.pullback.fst p t.val
  have f : j ≫ l = r := Limits.pullback.lift_fst _ _ _
  let z := directed_centre K (closedPoint R) p b G t hg
  refine ⟨t,fun i y => ?_⟩
  obtain ⟨P,hP⟩ := H.charts i y
  refine ⟨P,incidence_pullback K G hg E a i y P (fun k => baseEquation p (u i k)) j l
    f z (parameterOn K (projection K p t)) (d i) hP ?_⟩
  intro k
  have h := directed_equation s hs base p v (u i k) (j ((E i).subschemeι y))
  rw [hv] at h
  exact h
end

end
end EPI.Incidence.PlaneMotion
