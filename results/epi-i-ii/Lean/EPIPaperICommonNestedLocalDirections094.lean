import EPIPaperICommonNestedLiftTest094
import EPIPaperICommonNestedPointedMaps094

/-! I 2.6. All local equations and the line on each first-order fibre come from the given family. -/

namespace EPI.Incidence.NormalDirections.Nested
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.ExtRow
open EPI.Incidence.NormalDirections.Tangent
open EPI.ExtRow.Thickening
open IsLocalRing
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}}

section
/-! Paper I, Proposition 2.6. Canonical directions and all lifts of marked line bundles. -/
variable (K : Type u) [Field K] {S : Scheme.{u}} [S.Over (Spec (.of K))]
  (s : Spec (.of K) ⟶ S) (p : Y ⟶ S) [Flat p]
  [X.Over (Spec (.of K))] {r : X ⟶ Y}
  (b : IsPullback r (X ↘ Spec (.of K)) p s)
  (v : Directions K s)

/-- The thickening and all identifications are built from the given
family. The only choice is a representative of the parameter row. -/
def alongPoint : Direction r where
  Y := total K p v
  f := Limits.pullback.fst p v.val
  j := inclusion K p v b
  h := Limits.pullback.lift_fst _ _ _
  ε := parameterOn K (projection K p v)
  T := Classical.choose (dual_model (K:=K) (f:=projection K p v) (fibre_square K p v b)).2
  hp := Classical.choose_spec (dual_model (K:=K) (f:=projection K p v) (fibre_square K p v b)).2

instance along_closed : IsClosedImmersion (alongPoint K s p b v).j :=
  centre_closed K s p b v

instance along_over : (alongPoint K s p b v).Y.Over (Spec (.of K)) :=
  total_over K p v

instance along_isOver : (alongPoint K s p b v).j.IsOver (Spec (.of K)) :=
  inclusion_over K p v b

theorem along_induced :
    Induced (alongPoint K s p b v).j (alongPoint K s p b v).ε (directionParameter K s p b v) :=
  direction_induced K s p b v

/-- An extension to the total family supplies all the line bundles
on the dual fibres, without any further choices. -/
def baseChangedLine {V : Type*} (d : V → Direction r) {M : X.Modules}
    (N : InvertibleSheaf Y) (u : M ≅ (pullback r).obj N.obj) :
    LiftedLine d M where
  M := N
  u := u
  N v := (InvertibleSheaf.pullback (d v).f).obj N
  e _ := Iso.refl _
end

section
/-! Paper I, Proposition 2.6. Equations of a rational fibre pulled back from the base. -/
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  (p : Y ⟶ Spec (.of R)) [X.Over (Spec (.of (ResidueField R)))] {r : X ⟶ Y}
  (b : IsPullback r (X ↘ Spec (.of (ResidueField R))) p (closedPoint R))

/-- A common set of equations for the central fibre on the total
space of the family, independent of the test curves. -/
def baseEquation (x : maximalIdeal R) : Γ(Y,⊤) := baseScalar p x

include b in
theorem fibre_equations :
    r.ker = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range (baseEquation p))) := by
  rw [fibre_ideal p (CommRingCat.ofHom (residue R)) b residue_surjective,
    CommRingCat.hom_ofHom,ker_residue]
  have e : Set.range (baseEquation p) = (baseScalar p) '' (maximalIdeal R : Set R) := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨v,v.property,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨⟨v,hv⟩,rfl⟩
  rw [e,← Ideal.map_span,Ideal.span_eq]

include b in
theorem fibre_closed_point : IsClosedImmersion r :=
  fibre_closed p (CommRingCat.ofHom (residue R)) b residue_surjective

/-- Simultaneous linear evaluation of every equation, not just a basis. -/
def cotangentValue (x : maximalIdeal R) :
    Module.Dual (ResidueField R) (CotangentSpace R) →ₗ[ResidueField R] ResidueField R where
  toFun v := v ((maximalIdeal R).toCotangent x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end

section
/-! Paper I, Proposition 2.6. Reading pullbacks of the functions on the base. -/
variable {A B : CommRingCat.{u}} (p : Y ⟶ Spec A)
  (f : X ⟶ Y) (g : X ⟶ Spec B) (φ : A ⟶ B)

theorem scalar_square (w : f ≫ p = g ≫ Spec.map φ) (x : A) :
    f.appTop (baseScalar p x) = baseScalar g (φ x) := by
  change ((Scheme.ΓSpecIso A).inv ≫ p.appTop ≫ f.appTop) x = _
  rw [← Scheme.Hom.comp_appTop,w,Scheme.Hom.comp_appTop,← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality]
  rfl

theorem linear_eps {k : Type u} [Field k] (a : k) :
    (TrivSqZeroExt.inr a : DualNumber k) =
      algebraMap k (DualNumber k) a * DualNumber.eps := by
  change _ = TrivSqZeroExt.inl a * (TrivSqZeroExt.inr 1 : DualNumber k)
  rw [TrivSqZeroExt.inl_mul_inr,smul_eq_mul,mul_one]
end

section
/-! Paper I, Proposition 2.6. The actual local family evaluates its fibre equations linearly. -/
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  [(Spec (.of R)).Over (Spec (.of (ResidueField R)))]
  (s : ResidueField R →+* R) (hs : Function.RightInverse s (residue R))
  (base : (Spec (.of R)) ↘ Spec (.of (ResidueField R)) = Spec.map (CommRingCat.ofHom s))
  (p : Y ⟶ Spec (.of R)) [Flat p] [X.Over (Spec (.of (ResidueField R)))] {r : X ⟶ Y}
  (b : IsPullback r (X ↘ Spec (.of (ResidueField R))) p (closedPoint R))

/-- The direction on the given family corresponding to a tangent
vector of the local base. -/
abbrev localDirection (v : Module.Dual (ResidueField R) (CotangentSpace R)) : Direction r :=
  alongPoint (ResidueField R) (closedPoint R) p b (affinePoint s hs base v)

/-- Evaluating *all* the common equations at this point gives
the prescribed linear forms times the unique dual parameter. -/
theorem equations_evaluate (v : Module.Dual (ResidueField R) (CotangentSpace R)) :
    (localDirection s hs base p b v).Evaluates (baseEquation p) cotangentValue v := by
  let K := ResidueField R
  let a := affinePoint s hs base v
  let g := projection K p a
  let f := Limits.pullback.fst p a.val
  let j := inclusion K p a b
  let c : maximalIdeal R → DualNumber K :=
    fun x => algebraMap K (DualNumber K) (cotangentValue x v)
  refine ⟨fun x => baseScalar g (c x),?_,?_⟩
  · intro x
    change f.appTop (baseScalar p x) = baseScalar g (c x) * baseScalar g DualNumber.eps
    have h : f ≫ p = g ≫ Spec.map (CommRingCat.ofHom (tangentMap s hs v)) :=
      Limits.pullback.condition
    rw [scalar_square p f g _ h]
    change baseScalar g (tangentMap s hs v x) = _
    rw [tangent_entry,linear_eps,_root_.map_mul]
    rfl
  · intro x
    have w : j ≫ g = (X ↘ Spec (.of K)) ≫ Spec.map (Thickening.reduction K) :=
      inclusion_proj K p a b
    exact scalar_square g j _ _ w (c x)
end

section
/-! Paper I, Proposition 2.6. The original realization property in local cotangent coordinates. -/
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  [(Spec (.of R)).Over (Spec (.of (ResidueField R)))]
  (s : ResidueField R →+* R) (hs : Function.RightInverse s (residue R))
  (base : (Spec (.of R)) ↘ Spec (.of (ResidueField R)) = Spec.map (CommRingCat.ofHom s))
  (p : Y ⟶ Spec (.of R)) [Flat p] [X.Over (Spec (.of (ResidueField R)))] {r : X ⟶ Y}
  (b : IsPullback r (X ↘ Spec (.of (ResidueField R))) p (closedPoint R))

abbrev localParameter (v : Module.Dual (ResidueField R) (CotangentSpace R)) :
    Parameter (localDirection s hs base p b v).j :=
  directionParameter (ResidueField R) (closedPoint R) p b (affinePoint s hs base v)

theorem local_induced (v : Module.Dual (ResidueField R) (CotangentSpace R)) :
    Induced (localDirection s hs base p b v).j (localDirection s hs base p b v).ε
      (localParameter s hs base p b v) :=
  along_induced (ResidueField R) (closedPoint R) p b (affinePoint s hs base v)

variable [Smooth (X ↘ Spec (.of (ResidueField R)))] {J : Type*}

/-- In the regular local case the simultaneous realization condition
of (2.2) may be read on precisely the dual of the cotangent space. -/
theorem local_realizes (C : J → X.IdealSheafData) :
    Realizes (ResidueField R) (closedPoint R) p b C ↔
    ∀ T : ∀ a, conormalRows (C a), ∃ v, ∀ a,
      ∃! e, (curve (ResidueField R) (localDirection s hs base p b v).j
        (localParameter s hs base p b v) (C a)).Fixed (T a) e := by
  constructor
  · intro h T
    obtain ⟨a,ha⟩ := h T
    obtain ⟨v,rfl⟩ := (affinePoint_bijective s hs base).surjective a
    exact ⟨v,ha⟩
  · intro h T
    obtain ⟨v,hv⟩ := h T
    exact ⟨affinePoint s hs base v,hv⟩
end

end
end EPI.Incidence.NormalDirections.Nested
