import EPIPaperICommonNormalDirectionsStalkEvaluation094

/-! I, 2.6. Prescribing all normal germs at an SNC point. -/

namespace EPI.Incidence.NormalDirections.Tangent
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}}
open Opposite TopologicalSpace

section
/-! Paper I, Proposition 2.6. Support and local equations of the normal targets. -/
/-- Outside a closed image the pushed-forward module has zero stalk. -/
theorem outside (g : Y ⟶ X) [IsClosedImmersion g] (N : Y.Modules)
    (x : X) (hx : x ∉ Set.range g) :
    Subsingleton (((pushforward g).obj N).presheaf.stalk x) := by
  let P := ((pushforward g).obj N).presheaf
  constructor
  intro a b
  obtain ⟨U,hU,u,rfl⟩ := P.exists_germ_eq a
  obtain ⟨V,hV,v,rfl⟩ := P.exists_germ_eq b
  let C : X.Opens := ⟨(Set.range g)ᶜ, g.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let W := U ⊓ V ⊓ C
  have h : x ∈ W := ⟨⟨hU,hV⟩,hx⟩
  let i : W ⟶ U := homOfLE (inf_le_of_left_le inf_le_left)
  let j : W ⟶ V := homOfLE (inf_le_of_left_le inf_le_right)
  refine P.germ_ext W h i j ?_
  let u' : Γ(N, g ⁻¹ᵁ W) := P.map i.op u
  let v' : Γ(N, g ⁻¹ᵁ W) := P.map j.op v
  refine TopCat.Presheaf.section_ext ⟨N.presheaf,N.isSheaf⟩ (g ⁻¹ᵁ W) u' v' ?_
  intro y hy
  exact False.elim (hy.2 ⟨y,rfl⟩)

variable (I : X.IdealSheafData) (x : X)

/-- A chosen local equation, regarded as a germ of the ideal sheaf. -/
def LocalGenerator (s : I.sheaf.presheaf.stalk x) : Prop :=
  ∃ (U : X.Opens) (hx : x ∈ U) (t : Γ(I.sheaf,U)),
    IsAffineOpen U ∧ Submodule.span Γ(X,U) {t} = ⊤ ∧ I.sheaf.presheaf.germ U x hx t = s

theorem LocalGenerator.normal_injective [(conormal I).IsFinitePresentation]
    [(conormal I).IsQuasicoherent] (y : I.subscheme)
    {s : I.sheaf.presheaf.stalk (I.subschemeι y)}
    (hs : LocalGenerator I (I.subschemeι y) s) :
    Function.Injective (fun v => normalValue I y v s) := by
  obtain ⟨U,hx,t,hU,ht,rfl⟩ := hs
  exact normalValue_injective I y hU hx t ht
end

section
/-! Paper I, Proposition 2.6. One scalar condition per incident branch of an SNC divisor. -/
variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
  (I : X.IdealSheafData)
  [(X.relativeDifferentials R).IsFinitePresentation]
  [(conormal I).IsFinitePresentation] [(conormal I).IsQuasicoherent]

abbrev normalImage (I : X.IdealSheafData) : X.Modules :=
  (pushforward I.subschemeι).obj (normal I)

/-- A prescription in the normal germ gives one scalar condition
on the vector in the ambient cotangent dual. -/
theorem lift_coordinate (x : X) (h : x ∈ Set.range I.subschemeι)
    {s : I.sheaf.presheaf.stalk x} (hs : LocalGenerator I x s)
    (v : (normalImage I).presheaf.stalk x) :
    ∃ r : X.presheaf.stalk x, ∀ θ : (tangent R X).presheaf.stalk x,
      dualAt (X.relativeDifferentials R) x θ (infinitesimal x R (equation I x s)) = r →
      (normalMap R I).stalkₗ x θ = v := by
  obtain ⟨y,rfl⟩ := h
  obtain ⟨r,hr⟩ := I.subschemeι.stalkMap_surjective y (normalValue I y v s)
  refine ⟨r, fun θ hθ => ?_⟩
  apply LocalGenerator.normal_injective I y hs
  exact (normal_stalk R I y θ s).trans ((congrArg (I.subschemeι.stalkMap y).hom hθ).trans hr)

variable {J : Type*} (C : J → X.IdealSheafData)

abbrev Through (x : X) := {j : J // x ∈ Set.range (C j).subschemeι}

/-- Simple normal crossings in the cotangent coordinates of a smooth
surface. Only the branches through x occupy basis slots. -/
def CrossingsAt (x : X) : Prop :=
  ∃ (b : Module.Basis (Fin 2) (X.presheaf.stalk x)
        ((X.relativeDifferentials R).presheaf.stalk x))
    (slot : Through C x → Fin 2), Function.Injective slot ∧
      ∀ j : Through C x, ∃ s : (C j.val).sheaf.presheaf.stalk x,
        LocalGenerator (C j.val) x s ∧
        infinitesimal x R (equation (C j.val) x s) = b (slot j)

omit [(X.relativeDifferentials R).IsFinitePresentation] in
theorem at_most_two (x : X) (h : CrossingsAt R C x) :
    Nat.card (Through C x) ≤ 2 := by
  obtain ⟨_,slot,e,_⟩ := h
  simpa using Nat.card_le_card_of_injective slot e
end

section
/-! Paper I, Proposition 2.6. Simultaneous prescription of normal germs at arbitrary crossings. -/
variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
  {J : Type*} (C : J → X.IdealSheafData)
  [(X.relativeDifferentials R).IsFinitePresentation]
  [∀ j, (conormal (C j)).IsFinitePresentation]
  [∀ j, (conormal (C j)).IsQuasicoherent]

/-- Simultaneous stalk surjectivity. Assign the normal coordinates
at the branches through x and extend by zero in the remaining basis
slots. Curves avoiding x have zero direct-image stalk there. -/
theorem prescribe_normal_germs (x : X) (h : CrossingsAt R C x)
    (v : ∀ j, (normalImage (C j)).presheaf.stalk x) :
    ∃ θ : (tangent R X).presheaf.stalk x,
      ∀ j, (normalMap R (C j)).stalkₗ x θ = v j := by
  classical
  obtain ⟨b,slot,e,c⟩ := h
  choose s hs ds using c
  choose r hr using fun j : Through C x =>
    lift_coordinate R (C j.val) x j.property (hs j) (v j.val)
  let f := Function.extend slot r (fun _ => 0)
  let z := b.constr (X.presheaf.stalk x) f
  refine ⟨(dualAt (X.relativeDifferentials R) x).symm z,fun i => ?_⟩
  by_cases hi : x ∈ Set.range (C i).subschemeι
  · let j : Through C x := ⟨i,hi⟩
    apply hr j
    rw [LinearEquiv.apply_symm_apply,ds j]
    exact (b.constr_basis _ f (slot j)).trans (e.extend_apply r _ j)
  · exact (outside (C i).subschemeι (normal (C i)) x hi).elim _ _
end

end
end EPI.Incidence.NormalDirections.Tangent
