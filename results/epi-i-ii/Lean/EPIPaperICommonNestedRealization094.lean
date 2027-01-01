import EPIPaperICommonNestedCentral094

/-! I 2.6. Equation (2.2) and simultaneous realization from the two defining ideals. -/

namespace EPI.Incidence.NormalDirections.Nested
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.ExtRow
open EPI.Incidence.NormalDirections.Tangent
open TauCeti.AlgebraicGeometry (cotangentMap cotangentMap_comp)
open TauCeti.AlgebraicGeometry (FiniteLocallyFreeSheaf)
open scoped AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}}

section
/-! Paper I, Proposition 2.6. Injectivity at the far left, and the extension of the conormal sheaf on the curve. -/
variable (K : Type u) [Field K] [Y.Over (Spec (.of K))] [X.Over (Spec (.of K))]
  (j : X ⟶ Y) [j.IsOver (Spec (.of K))] [IsClosedImmersion j]
  [Smooth (X ↘ Spec (.of K))]

/-- The untwisted row is built from the ideal of j, on the same X. -/
def raw : ExtRow ((pullback j).obj j.ker.sheaf) (X.relativeDifferentials K) where
  E := (pullback j).obj (Y.relativeDifferentials K)
  i := (central_short K j).choose
  p := cotangentMap K j
  w := (central_short K j).choose_spec.2.choose
  short := (central_short K j).choose_spec.2.choose_spec

theorem raw_equation : Equation K j.ker j (raw K j).i :=
  (central_short K j).choose_spec.1

theorem raw_mono (g : Z ⟶ X) :
    Mono ((pullback g).map (raw K j).i) := by
  let _ : ∀ x : X, Module.Projective (X.presheaf.stalk x)
      ((X.relativeDifferentials K).presheaf.stalk x) :=
    fun x => FiniteLocallyFreeSheaf.projective_stalk
      (FiniteLocallyFreeSheaf.relativeDifferentials K X) x
  exact projective_pull_mono (raw K j) g

variable (I : X.IdealSheafData)

include K in
theorem inc_mono : Mono (inc j I) := by
  obtain ⟨d,h⟩ := equations j I K
  have t := equations_left j I K h (raw K j).i (raw_equation K j)
  have a : Mono (inc j I ≫ d) := t.symm ▸ raw_mono K j I.subschemeι
  exact mono_of_mono (inc j I) d

def curveRaw : ExtRow ((pullback I.subschemeι).obj ((pullback j).obj j.ker.sheaf)) (conormal I) where
  E := twice j I (ambientIdeal j I).sheaf
  i := inc j I
  p := out j I
  w := inc_out j I
  short := ShortComplex.ShortExact.mk' (conormal_exact j I) (inc_mono K j I) (out_epi j I)
end

section
/-! Paper I, Proposition 2.6. Both rows use the very same differential of the first-order parameter. -/
variable {A B : X.Modules} (P : ExtRow A B) (e : unitLine X ≅ A)

def framed : ExtRow (unitLine X) B :=
  repack P.sc P.short e (Iso.refl P.E)

theorem framed_i : (framed P e).i = e.hom ≫ P.i := by
  change e.hom ≫ P.i ≫ 𝟙 _ = _
  rw [Category.comp_id]

theorem framed_p : (framed P e).p = P.p := by
  change 𝟙 _ ≫ P.p = _
  rw [Category.id_comp]

variable (K : Type u) [Field K] [Y.Over (Spec (.of K))] [X.Over (Spec (.of K))]
  (j : X ⟶ Y) [j.IsOver (Spec (.of K))] [IsClosedImmersion j]
  [Smooth (X ↘ Spec (.of K))]

abbrev Parameter (j : X ⟶ Y) := unitLine X ≅ (pullback j).obj j.ker.sheaf

variable (t : Parameter j) (I : X.IdealSheafData)

def surface : CotangentRow K X := framed (raw K j) t

def onCurveParameter : unitLine I.subscheme ≅
    (pullback I.subschemeι).obj ((pullback j).obj j.ker.sheaf) :=
  (pullbackObjUnitIso I.subschemeι).symm ≪≫ (pullback I.subschemeι).mapIso t

def curve : conormalRows I :=
  framed (curveRaw K j I) (onCurveParameter j t I)

theorem actual_diagram :
    CotangentDiagram K I (surface K j t) (curve K j t I) := by
  obtain ⟨d,h⟩ := equations j I K
  refine ⟨d,?_,?_⟩
  · unfold surface curve
    rw [framed_i,framed_i]
    change (((pullbackObjUnitIso I.subschemeι).inv ≫ (pullback I.subschemeι).map t.hom) ≫
      inc j I) ≫ d = (pullbackObjUnitIso I.subschemeι).inv ≫
        (pullback I.subschemeι).map (t.hom ≫ (raw K j).i)
    have k := equations_left j I K h (raw K j).i (raw_equation K j)
    rw [Category.assoc,k,Category.assoc,Functor.map_comp]
    rfl
  unfold surface curve
  rw [framed_p,framed_p]
  exact equations_right j I K h
end

section
/-! Paper I, Proposition 2.6. Independent realization on actual thickenings of a fixed central scheme. -/
variable (K : Type u) [Field K] [Y.Over (Spec (.of K))] [X.Over (Spec (.of K))]
  (j : X ⟶ Y) [j.IsOver (Spec (.of K))] [IsClosedImmersion j]
  [Smooth (X ↘ Spec (.of K))]

instance surface_finite [LocallyOfFinitePresentation (Y ↘ Spec (.of K))] (t : Parameter j) :
    (surface K j t).E.IsFinitePresentation := by
  change ((pullback j).obj (Y.relativeDifferentials K)).IsFinitePresentation
  infer_instance

variable {J V : Type*} (C : J → X.IdealSheafData)
  (d : ∀ a, (C a).IsEffectiveCartier)
  (zero : ∀ a, Subsingleton (Cohomology (normal (C a)) 0))
  (W : V → Scheme.{u}) [∀ v, (W v).Over (Spec (.of K))]
  [∀ v, LocallyOfFinitePresentation (W v ↘ Spec (.of K))]
  (f : ∀ v, X ⟶ W v) [∀ v, (f v).IsOver (Spec (.of K))] [∀ v, IsClosedImmersion (f v)]
  (t : ∀ v, Parameter (f v))

include d zero

/-- Equation (2.2) for a collection of first-order ambient schemes
with a fixed central scheme and a specified generator of its conormal
line. No compatibility diagrams are additional hypotheses. -/
theorem equation_2_2 :
    (∀ T : ∀ a, conormalRows (C a), ∃ v, ∀ a,
      ∃! e, (curve K (f v) (t v) (C a)).Fixed (T a) e) ↔
    Function.Surjective (normalArrow K C ∘ (fun v => ksClass K (surface K (f v) (t v)))) :=
  simultaneous_cotangent K C d zero (fun v => surface K (f v) (t v))
    (fun v a => curve K (f v) (t v) (C a))
    (fun v a => actual_diagram K (f v) (t v) (C a))

theorem log_equivalence [Fintype J] (snc : ∀ x, CrossingsAt K C x)
    (h₂ : Subsingleton (Cohomology (tangent K X) 2))
    (s : Function.Surjective (fun v => ksClass K (surface K (f v) (t v)))) :
    (∀ T : ∀ a, conormalRows (C a), ∃ v, ∀ a,
      ∃! e, (curve K (f v) (t v) (C a)).Fixed (T a) e) ↔
    Subsingleton (Cohomology (logTangent K C) 2) :=
  simultaneous_log K C d zero (fun v => surface K (f v) (t v))
    (fun v a => curve K (f v) (t v) (C a))
    (fun v a => actual_diagram K (f v) (t v) (C a)) snc h₂ s
end

end
end EPI.Incidence.NormalDirections.Nested
