import EPIPaperICommonNormalDirectionsBoundaryOne094
import EPIPaperICommonNormalDirectionsCohomology094
import EPICohomologyRestrictionIso
import EPIConormalRigidComparison

/-! I, 2.6. The fixed identifications for all deformation directions. -/

namespace EPI.Incidence.NormalDirections.Tangent
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.ExtRow
open EPI.Incidence.Coble.NormalPencil
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}}

section
/-! Paper I, Proposition 2.6. A single identification for all conormal extensions by duality. -/
variable {A : X.Modules} (g : Y ⟶ X) (L : InvertibleSheaf Y)

/-- A diagram on the central curve. Neither cohomology nor a choice of
splitting occurs in its two conditions. -/
def DualDiagram (D : ExtRow A (unitLine X)) (R : LineExtension.Rows L)
    (r : (pullback g).obj A ⟶ L.obj.dual) : Prop :=
  ∃ m : (pullback g).obj D.E ⟶ R.E.dual,
    (pullback g).map D.i ≫ m = r ≫ dualIn L R ∧
    m ≫ dualOut L R = (pullback g).map D.p ≫ (pullbackObjUnitIso g).hom

theorem left_square {U V W B Z T : Y.Modules} (i : U ⟶ V) (m : V ⟶ W)
    (r : U ⟶ B) (b : B ⟶ W) (s : Z ⟶ T) (j : T ≅ W) (l : Z ≅ B)
    (hi : i ≫ m = r ≫ b) (hs : s ≫ j.hom = l.hom ≫ b) :
    i ≫ m ≫ j.inv = (r ≫ l.inv) ≫ s := by
  apply (cancel_mono j.hom).mp
  simp only [Category.assoc, hs, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc, hi]

theorem right_square {U V W B Z T : Y.Modules} (m : U ⟶ V) (b : V ⟶ W)
    (p : U ⟶ B) (r : B ⟶ W) (s : Z ⟶ T) (j : Z ≅ V) (l : W ≅ T)
    (hp : m ≫ b = p ≫ r) (hs : j.hom ≫ b = s ≫ l.inv) :
    (m ≫ j.inv) ≫ s = p ≫ r ≫ l.hom := by
  apply (cancel_mono l.inv).mp
  rw [Category.assoc,← hs,Category.assoc m, j.inv_hom_id_assoc,hp,
    Category.assoc,Category.assoc,Iso.hom_inv_id,Category.comp_id]

/-- One fixed change of coordinates on the normal cohomology group
works for every tangent direction and every extension. -/
theorem dual_boundary :
    ∃ c : Cohomology L.obj.dual 1 ≃+ Cohomology L.obj.dual 1,
    ∀ (D : ExtRow A (unitLine X)) (R : LineExtension.Rows L)
      (r : (pullback g).obj A ⟶ L.obj.dual), DualDiagram g L D R r →
      c (cohomologyMap r 1 (g.cohomologyPullback A 1 (boundaryOne D))) =
        LineExtension.value L R := by
  obtain ⟨l,e⟩ := untwisted_dual L
  refine ⟨(cohomologyAddEquivOfIso l 1).symm.trans
    (cohomologyAddEquivOfIso (LineExtension.unitor L) 1),?_⟩
  rintro D R r ⟨m,h₁,h₂⟩
  obtain ⟨j,hj,hj'⟩ := e R
  apply congrArg (cohomologyAddEquivOfIso (LineExtension.unitor L) 1)
  apply boundary_comparison g L D R r l (m ≫ j.inv)
  · exact left_square _ _ _ _ _ j l h₁ hj
  · exact right_square _ _ _ _ _ j (LineExtension.trivialization L) h₂ hj'
end

section
/-! Paper I, Proposition 2.6. The fixed cohomology coordinate for every curve, independent of the ambient deformation. -/
variable (K : Type u) [Field K] [X.Over (Spec (.of K))]

variable (I : X.IdealSheafData)

/-- The normal restriction with the adjunction removed. -/
def adjointNormal : (pullback I.subschemeι).obj (tangent K X) ⟶ normal I :=
  ((pullbackPushforwardAdjunction I.subschemeι).homEquiv _ _).symm (normalMap K I)

def NormalDiagram (d : I.IsEffectiveCartier)
    (D : ExtRow (tangent K X) (unitLine X)) (R : conormalRows I) : Prop :=
  DualDiagram I.subschemeι (conormalBundle d) D R (adjointNormal K I)

/-- The two cohomology identifications and the convention for dualizing
an extension contribute only one fixed automorphism for the entire family. -/
theorem diagram_coordinate (d : I.IsEffectiveCartier) :
    ∃ c : Cohomology (normal I) 1 ≃+ Cohomology (normal I) 1,
      ∀ (D : ExtRow (tangent K X) (unitLine X)) (R : conormalRows I),
        NormalDiagram K I d D R →
        c (onCurve K I 1 (cohomologyMapBaseLinear K X (normalMap K I) 1 (boundaryOne D))) =
          extensionClass d R := by
  obtain ⟨e,he⟩ := dual_boundary (A := tangent K X) I.subschemeι (conormalBundle d)
  let b := (onCurve K I 1).toAddEquiv
  let a := directIso I.subschemeι (normal I) 1
  refine ⟨b.symm.trans (a.trans e),fun D R h => ?_⟩
  let v := boundaryOne D
  let z := cohomologyMap (normalMap K I) 1 v
  change e (a (b.symm (b z))) = _
  refine (congrArg (fun t => e (a t)) (b.symm_apply_apply z)).trans ?_
  refine (congrArg e (adjoint_restriction I.subschemeι (normalMap K I) 1 v)).trans ?_
  exact he D R (adjointNormal K I) h
end

section
/-! Paper I, Proposition 2.6. Extension classes and the Kodaira-Spencer boundary on arbitrary families of curves. -/
variable (K : Type u) [Field K] [X.Over (Spec (.of K))]

variable {J V : Type*} (C : J → X.IdealSheafData)
  (d : ∀ j, (C j).IsEffectiveCartier)
  (D : V → ExtRow (tangent K X) (unitLine X))
  (R : ∀ (_ : V) (j : J), conormalRows (C j))

/-- For negative curves the comparison is even unique on each middle
object. No bound on the number of curves, SNC assumption, or dimension
count is needed for this part. -/
theorem simultaneous_of_diagrams
    (zero : ∀ j, Subsingleton (Cohomology (normal (C j)) 0))
    (h : ∀ v j, NormalDiagram K (C j) (d j) (D v) (R v j)) :
    (∀ T : ∀ j, conormalRows (C j), ∃ v, ∀ j, ∃! e, (R v j).Fixed (T j) e) ↔
      Function.Surjective (normalArrow K C ∘ (fun v => boundaryOne (D v))) := by
  choose a ha using fun j => diagram_coordinate K (C j) (d j)
  have he (v : V) (j : J) : a j (normalArrow K C (boundaryOne (D v)) j) =
      extensionClass (d j) (R v j) := ha j (D v) (R v j) (h v j)
  constructor
  · intro p x
    choose T hT using fun j => (classify_conormal (d j)).1 (a j (x j))
    obtain ⟨v,hv⟩ := p T
    refine ⟨v,funext fun j => (a j).injective ?_⟩
    exact (he v j).trans (((classify_rigid (d j) (zero j) _ _).mp (hv j)).trans (hT j))
  · intro p T
    obtain ⟨v,hv⟩ := p (fun j => (a j).symm (extensionClass (d j) (T j)))
    refine ⟨v,fun j => (classify_rigid (d j) (zero j) _ _).mpr ?_⟩
    exact (he v j).symm.trans
      ((congrArg (a j) (congrFun hv j)).trans ((a j).apply_symm_apply _))
end

end
end EPI.Incidence.NormalDirections.Tangent
