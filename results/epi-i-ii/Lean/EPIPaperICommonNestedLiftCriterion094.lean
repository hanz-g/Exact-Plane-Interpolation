import EPIPaperICommonNestedIdealTerm094

/-! I 2.6. Vanishing of the normal component is equivalent to an actual section lift. -/

namespace EPI.Incidence.NormalDirections.Nested
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.ExtRow
open EPI.Incidence.NormalDirections.Tangent
open EPI.ExtRow.Thickening
open EPI.Incidence.Coble.NormalPencil
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}}

section
/-! Paper I, Proposition 2.6. A fixed first arrow suffices for transporting the splitting condition. -/
variable {A B : X.Modules} (D E : ExtRow A B)

theorem right_iff_left :
    (∃ r, r ≫ D.p = 𝟙 B) ↔ ∃ l, D.i ≫ l = 𝟙 A := by
  constructor
  · rintro ⟨r,hr⟩
    let p := ShortComplex.Splitting.ofExactOfSection D.sc D.short.exact r hr D.short.mono_f
    exact ⟨p.r,p.f_r⟩
  rintro ⟨l,hl⟩
  let p := ShortComplex.Splitting.ofExactOfRetraction D.sc D.short.exact l hl D.short.epi_g
  exact ⟨p.s,p.s_g⟩

/-- No normalization of the quotient line or scalar hypothesis is needed. -/
theorem split_transport (m : D.E ≅ E.E) (h : D.i ≫ m.hom = E.i) :
    (∃ r, r ≫ D.p = 𝟙 B) ↔ ∃ r, r ≫ E.p = 𝟙 B := by
  rw [right_iff_left,right_iff_left]
  constructor
  · rintro ⟨l,hl⟩
    exact ⟨m.inv ≫ l,by rw [← h,Category.assoc,m.hom_inv_id_assoc,hl]⟩
  rintro ⟨l,hl⟩
  exact ⟨m.hom ≫ l,by rw [← Category.assoc,h,hl]⟩

theorem zero_transport {I : X.IdealSheafData} (d : I.IsEffectiveCartier)
    (R S : conormalRows I) (m : R.E ≅ S.E) (h : R.i ≫ m.hom = S.i) :
    extensionClass d R = 0 ↔ extensionClass d S = 0 :=
  ((classify_conormal d).2.2 R).trans ((split_transport R S m h).trans
    ((classify_conormal d).2.2 S).symm)
end

section
/-! Paper I, Proposition 2.6. Lifting the section on the first-order family is equivalent to splitting the canonical row. -/
variable (K : Type u) [Field K] [Y.Over (Spec (.of K))] [X.Over (Spec (.of K))]
  (j : X ⟶ Y) [j.IsOver (Spec (.of K))] [IsClosedImmersion j]
  [Smooth (X ↘ Spec (.of K))] [IsIntegral X]
  {L : X.Modules} (C : Realized K L) (t : Parameter j) {x : Γ(Y,⊤)} (u : Induced j x t)
  (T : Thickening x (central j)) (hp : T.p = quotient j)
  (N : InvertibleSheaf Y) (e : L ≅ (pullback j).obj N.obj)

include hp u in
theorem velocity_vanishes :
    C.velocityClass j T N e = 0 ↔ extensionClass C.cartier (curve K j t C.ideal) = 0 := by
  obtain ⟨a,b,z,h,c,hz,ha⟩ := parameter_row C j T N e hp
  subst a
  let D : conormalRows C.ideal := ⟨_,_,b,z,h⟩
  rw [c]
  exact zero_transport C.cartier D (curve K j t C.ideal)
    ((pullbackComp C.ideal.subschemeι j).app (ambientIdeal j C.ideal).sheaf).symm
    (curve_linear K j t C.ideal u hz)

include hp u in
theorem section_lifts :
    extensionClass C.cartier (curve K j t C.ideal) = 0 ↔ ∃ v : Γ(N.obj,⊤),
      j.pullbackSections N.obj ⊤ v =
        ((pullback j).obj N.obj).unitHomEquivTop (C.equationArrow ≫ e.hom) :=
  (velocity_vanishes K j C t u T hp N e).symm.trans (C.velocity_zero j T N e hp)
end

section
/-! Paper I, Proposition 2.6. The normal component of the Kodaira-Spencer map detects section
liftability on the actual infinitesimal family. -/
variable (K : Type u) [Field K] [Y.Over (Spec (.of K))] [X.Over (Spec (.of K))]
  (j : X ⟶ Y) [j.IsOver (Spec (.of K))] [IsClosedImmersion j]
  [Smooth (X ↘ Spec (.of K))] [LocallyOfFinitePresentation (Y ↘ Spec (.of K))]
  (t : Parameter j) (I : X.IdealSheafData)

theorem ks_vanishes (d : I.IsEffectiveCartier) :
    onCurve K I 1 (cohomologyMapBaseLinear K X (normalMap K I) 1
      (ksClass K (surface K j t))) = 0 ↔ extensionClass d (curve K j t I) = 0 := by
  obtain ⟨c,h⟩ := diagram_coordinate K I d
  have z := h _ _ (normalDiagram_of_cotangent K I d _ _ (actual_diagram K j t I))
  rw [← z, map_eq_zero_iff c c.injective]
  rfl

variable [IsIntegral X] {L : X.Modules} (C : Realized K L)
  {π : Y ⟶ Spec (CommRingCat.of (DualNumber K))} [Flat π]
  (sq : IsPullback j (X ↘ Spec (.of K)) π (Spec.map (Thickening.reduction K)))
  (N : InvertibleSheaf Y) (e : L ≅ (pullback j).obj N.obj)

theorem section_iff :
    onCurve K C.ideal 1 (cohomologyMapBaseLinear K X (normalMap K C.ideal) 1
      (ksClass K (surface K j (epsilon K sq)))) = 0 ↔
      ∃ v : Γ(N.obj,⊤), j.pullbackSections N.obj ⊤ v =
        ((pullback j).obj N.obj).unitHomEquivTop (C.equationArrow ≫ e.hom) := by
  obtain ⟨_,T,hp⟩ := dual_model sq
  exact (ks_vanishes K j (epsilon K sq) C.ideal C.cartier).trans
    (section_lifts K j C _ (epsilon_induced K sq) T hp N e)
end

end
end EPI.Incidence.NormalDirections.Nested
