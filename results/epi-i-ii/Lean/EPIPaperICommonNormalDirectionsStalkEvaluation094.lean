import EPIPaperICommonNormalDirectionsTangentStalk094
import TauCeti.AlgebraicGeometry.Modules.Differentials.Stalk

/-! I, 2.6. The action of the vector-field stalk on the ideal stalk, including the direct image. -/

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
/-! Paper I, Proposition 2.6. Germs of the direct image and of the adjunction unit. -/
variable (g : Y ⟶ X) (N : Y.Modules) (y : Y)

/-- Read a germ of a direct image at a point of its support. -/
def directStalk : ((pushforward g).obj N).presheaf.stalk (g y) → N.presheaf.stalk y :=
  N.presheaf.stalkPushforward AddCommGrpCat g.base y

theorem directStalk_germ (U : X.Opens) (h : g y ∈ U) (v : Γ((pushforward g).obj N,U)) :
    directStalk g N y (((pushforward g).obj N).presheaf.germ U (g y) h v) =
      N.presheaf.germ (g ⁻¹ᵁ U) y h v :=
  ConcreteCategory.congr_hom
    (TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat g.base N.presheaf U y h) v

theorem directStalk_injective [IsClosedImmersion g] :
    Function.Injective (directStalk g N y) := by
  have h := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    AddCommGrpCat (f := g.base) g.isEmbedding.isInducing N.presheaf y
  exact ((ConcreteCategory.isIso_iff_bijective _).mp h).1

variable (M : X.Modules)

/-- The restriction of a module germ. -/
def pullGerm : M.presheaf.stalk (g y) → ((pullback g).obj M).presheaf.stalk y :=
  fun z => directStalk g _ y
    (((pullbackPushforwardAdjunction g).unit.app M).stalkₗ (g y) z)

theorem pullGerm_section (U : X.Opens) (h : g y ∈ U) (s : Γ(M,U)) :
    pullGerm g y M (M.presheaf.germ U (g y) h s) =
      ((pullback g).obj M).presheaf.germ (g ⁻¹ᵁ U) y h (g.pullbackSections M U s) := by
  let u := (pullbackPushforwardAdjunction g).unit.app M
  exact (congrArg (directStalk g _ y) (u.stalkₗ_germ U (g y) h s)).trans
    (directStalk_germ g _ y U h (u.app U s))
end

section
/-! Paper I, Proposition 2.6. Representatives, equations and the germ of their differential. -/
variable (M N : X.Modules)

theorem pair_representatives (x : X) (t : M.presheaf.stalk x) (s : N.presheaf.stalk x) :
    ∃ (U : X.Opens) (h : x ∈ U) (v : Γ(M,U)) (w : Γ(N,U)),
      M.presheaf.germ U x h v = t ∧ N.presheaf.germ U x h w = s := by
  obtain ⟨A, hA, a, rfl⟩ := M.presheaf.exists_germ_eq t
  obtain ⟨B, hB, b, rfl⟩ := N.presheaf.exists_germ_eq s
  have h : x ∈ A ⊓ B := ⟨hA,hB⟩
  let i : A ⊓ B ⟶ A := homOfLE inf_le_left
  let j : A ⊓ B ⟶ B := homOfLE inf_le_right
  exact ⟨_,h,_,_,M.presheaf.germ_res_apply i x h a,N.presheaf.germ_res_apply j x h b⟩

variable (I : X.IdealSheafData) (x : X)

def equation : I.sheaf.presheaf.stalk x → X.presheaf.stalk x :=
  fun s => (unitStalkLinearEquiv x).symm (I.sheafι.stalkₗ x s)

theorem equation_germ (U : X.Opens) (hx : x ∈ U) (s : Γ(I.sheaf,U)) :
    equation I x (I.sheaf.presheaf.germ U x hx s) = X.presheaf.germ U x hx (I.sheafι.app U s) := by
  exact (congrArg (unitStalkLinearEquiv x).symm (I.sheafι.stalkₗ_germ U x hx s)).trans
    (unitStalkLinearEquiv_symm_germ x U hx (I.sheafι.app U s))

variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))]

def infinitesimal (a : X.presheaf.stalk x) : (X.relativeDifferentials R).presheaf.stalk x :=
  (X.relativeDifferentialsStalkEquiv R x).symm (KaehlerDifferential.D R _ a)

theorem infinitesimal_germ (U : X.Opens) (hx : x ∈ U) (a : Γ(X,U)) :
    infinitesimal x R (X.presheaf.germ U x hx a) =
      (X.relativeDifferentials R).presheaf.germ U x hx ((X.universalDerivation R).d a) :=
  X.relativeDifferentialsStalkEquiv_symm_D_germ R x U hx a
end

section
/-! Paper I, Proposition 2.6. The action of a vector-field germ on an arbitrary ideal germ. -/
variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
  (I : X.IdealSheafData) [(X.relativeDifferentials R).IsFinitePresentation]
  [(conormal I).IsFinitePresentation] (y : I.subscheme)

def normalValue (v : ((pushforward I.subschemeι).obj (normal I)).presheaf.stalk (I.subschemeι y))
    (s : I.sheaf.presheaf.stalk (I.subschemeι y)) : I.subscheme.presheaf.stalk y :=
  dualAt (conormal I) y (directStalk I.subschemeι (normal I) y v) (pullGerm I.subschemeι y I.sheaf s)

theorem normalValue_germ (U : X.Opens) (hx : I.subschemeι y ∈ U)
    (v : Γ((pushforward I.subschemeι).obj (normal I), U)) (s : Γ(I.sheaf,U)) :
    normalValue I y (((pushforward I.subschemeι).obj (normal I)).presheaf.germ U (I.subschemeι y) hx v)
        (I.sheaf.presheaf.germ U (I.subschemeι y) hx s) =
      I.subscheme.presheaf.germ (I.subschemeι ⁻¹ᵁ U) y hx
        (value (conormal I) v ((I.subschemeι).pullbackSections I.sheaf U s)) := by
  unfold normalValue
  rw [directStalk_germ, pullGerm_section]
  exact dualAt_germ (conormal I) y (I.subschemeι ⁻¹ᵁ U) hx _ _

/-- The stalk of the sheaf map at every point of the closed subscheme
is the normal derivation of the local ring, even if the two inputs
originally came from different open sets. -/
theorem normal_stalk (θ : (tangent R X).presheaf.stalk (I.subschemeι y))
    (s : I.sheaf.presheaf.stalk (I.subschemeι y)) :
    normalValue I y ((normalMap R I).stalkₗ (I.subschemeι y) θ) s =
      (I.subschemeι).stalkMap y (dualAt (X.relativeDifferentials R) (I.subschemeι y) θ
        (infinitesimal (I.subschemeι y) R (equation I (I.subschemeι y) s))) := by
  obtain ⟨U,h,t,w,rfl,rfl⟩ := pair_representatives _ _ (I.subschemeι y) θ s
  rw [(normalMap R I).stalkₗ_germ U (I.subschemeι y) h t,normalValue_germ,normalMap_value,
    equation_germ]
  erw [infinitesimal_germ (X:=X) (I.subschemeι y) R U h (I.sheafι.app U w),
    dualAt_germ (X.relativeDifferentials R) (I.subschemeι y) U h t]
  exact ((I.subschemeι).germ_stalkMap_apply U y h (act R t (I.sheafι.app U w))).symm
end

section
/-! Paper I, Proposition 2.6. Normal germs are tested on a single equation. -/
theorem functional_stalk_ext (P : X.Modules) [P.IsFinitePresentation]
    [P.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) (x : U)
    (z : Γ(P,U)) (hz : Submodule.span Γ(X,U) {z} = ⊤)
    (v w : (functional P).presheaf.stalk x)
    (e : dualAt P x v (P.germₗ x z) = dualAt P x w (P.germₗ x z)) : v = w := by
  apply (dualAt P x).injective
  refine (P.isBaseChange_germₗ x hU).algHom_ext _ _ ?_
  intro t
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp (hz.ge (Submodule.mem_top (x := t)))
  rw [germₗ_apply,germ_smul,_root_.map_smul,_root_.map_smul]
  rw [germₗ_apply] at e
  rw [e]

variable (I : X.IdealSheafData) [(conormal I).IsFinitePresentation]
  [(conormal I).IsQuasicoherent] (y : I.subscheme)

/-- A normal germ is recovered from one generator of the ideal on
an affine neighborhood, since the pulled-back generator spans. -/
theorem normalValue_injective {U : X.Opens} (hU : IsAffineOpen U) (hx : I.subschemeι y ∈ U)
    (s : Γ(I.sheaf,U)) (hs : Submodule.span Γ(X,U) {s} = ⊤) :
    Function.Injective (fun v => normalValue I y v (I.sheaf.presheaf.germ U (I.subschemeι y) hx s)) := by
  have hV := hU.preimage (I.subschemeι)
  let z : Γ(conormal I,I.subschemeι ⁻¹ᵁ U) := (I.subschemeι).pullbackSections I.sheaf U s
  have hz : Submodule.span Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U) {z} = ⊤ :=
    (I.subschemeι).span_singleton_pullbackSections_eq_top I.sheaf hU hV hs
  intro v w e
  apply directStalk_injective (I.subschemeι) (normal I) y
  refine functional_stalk_ext (conormal I) hV ⟨y,hx⟩ z hz _ _ ?_
  have ez := pullGerm_section (I.subschemeι) y I.sheaf U hx s
  change normalValue I y v (I.sheaf.presheaf.germ U (I.subschemeι y) hx s) =
    normalValue I y w (I.sheaf.presheaf.germ U (I.subschemeι y) hx s) at e
  unfold normalValue at e
  rw [ez] at e
  exact e
end

end
end EPI.Incidence.NormalDirections.Tangent
