import EPIActualNormalBundle
import TauCeti.AlgebraicGeometry.Modules.Differentials.Conormal
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

/-! I, 2.6. Tangent to normal on every open, by tensor pullback and adjunction. -/

namespace EPI.Incidence.NormalDirections.Tangent
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}}

section
/-! Paper I, Proposition 2.6. Pullback of the evaluation pairing on arbitrary sections. -/
abbrev functional (M : X.Modules) : X.Modules := (ihom M).obj (𝟙_ X.Modules)

def evaluate (M : X.Modules) : M ⊗ functional M ⟶ 𝟙_ X.Modules :=
  (ihom.ev M).app (𝟙_ X.Modules)

def value (M : X.Modules) {U : X.Opens}
    (φ : Γ(functional M, U)) (x : Γ(M, U)) : Γ(X, U) :=
  (evaluate M).app U (tmulRight M φ x)

variable (g : Y ⟶ X) (M N : X.Modules)

/-- Products of local sections commute with the strong monoidal pullback. -/
theorem pull_product (U : X.Opens) (x : Γ(M,U)) (y : Γ(N,U)) :
    (Functor.LaxMonoidal.μ (pullback g) M N).app (g ⁻¹ᵁ U)
        (tmulRight ((pullback g).obj M) (g.pullbackSections N U y)
          (g.pullbackSections M U x)) =
      g.pullbackSections (M ⊗ N) U (tmulRight M y x) := by
  rw [tmulRight_apply, ← g.δ_app_pullbackSections_μ M U N x y, ← tmulRight_apply]
  exact congrArg (fun z : (pullback g).obj (M ⊗ N) ⟶ (pullback g).obj (M ⊗ N) =>
    z.app (g ⁻¹ᵁ U) (g.pullbackSections (M ⊗ N) U (tmulRight M y x)))
    (Functor.Monoidal.δ_μ (pullback g) M N)

def pullPair :
    (pullback g).obj M ⊗ (pullback g).obj (functional M) ⟶ 𝟙_ Y.Modules :=
  Functor.LaxMonoidal.μ (pullback g) _ _ ≫
    (pullback g).map (evaluate M) ≫ (pullbackObjUnitIso g).hom

theorem pull_pair_value (U : X.Opens) (φ : Γ(functional M, U)) (x : Γ(M,U)) :
    (pullPair g M).app (g ⁻¹ᵁ U)
      (tmulRight ((pullback g).obj M) (g.pullbackSections (functional M) U φ)
        (g.pullbackSections M U x)) = g.app U (value M φ x) := by
  let V := g ⁻¹ᵁ U
  let z := tmulRight M φ x
  have e := pull_product g M (functional M) U x φ
  refine (congrArg (((pullback g).map (evaluate M) ≫
    (pullbackObjUnitIso g).hom).app V).hom e).trans ?_
  refine (congrArg ((pullbackObjUnitIso g).hom.app V).hom
    (g.pullbackSections_naturality _ U (evaluate M) z)).trans ?_
  exact g.pullbackObjUnitIso_hom_app_pullbackSections U (value M φ x)
end

section
/-! Paper I, Proposition 2.6. The dual of a map to the pullback and its local formula. -/
variable (g : Y ⟶ X) (M : X.Modules) (P : Y.Modules) (a : P ⟶ (pullback g).obj M)

/-- Transpose of a map into a pullback, with values in the actual
direct image of the dual. No local freeness is needed. -/
def transpose : functional M ⟶ (pushforward g).obj (functional P) :=
  (pullbackPushforwardAdjunction g).homEquiv _ _
    (curry (a ▷ (pullback g).obj (functional M) ≫ pullPair g M))

theorem transpose_app (U : X.Opens) (φ : Γ(functional M, U)) :
    (transpose g M P a).app U φ =
      (curry (a ▷ (pullback g).obj (functional M) ≫ pullPair g M)).app
        (g ⁻¹ᵁ U) (g.pullbackSections (functional M) U φ) := by
  rw [transpose, Adjunction.homEquiv_unit, Scheme.Hom.pullbackSections_apply]
  rfl

theorem value_curry {L : Y.Modules} (p : P ⊗ L ⟶ 𝟙_ Y.Modules)
    (V : Y.Opens) (z : Γ(L, V)) (x : Γ(P,V)) :
    value P ((curry p).app V z) x = p.app V (tmulRight P z x) := by
  unfold value
  refine (congrArg ((evaluate P).app V).hom
    (whiskerLeft_app_tmulRight P (curry p) z x).symm).trans ?_
  exact congrArg (fun f : P ⊗ L ⟶ 𝟙_ Y.Modules => f.app V (tmulRight P z x))
    ((uncurry_eq (curry p)).symm.trans (uncurry_curry p))

theorem transpose_value (U : X.Opens) (φ : Γ(functional M,U))
    (x : Γ(P,g ⁻¹ᵁ U)) (d : Γ(M,U))
    (e : a.app (g ⁻¹ᵁ U) x = g.pullbackSections M U d) :
    value P ((transpose g M P a).app U φ) x = g.app U (value M φ d) := by
  rw [transpose_app, value_curry]
  refine (congrArg ((pullPair g M).app (g ⁻¹ᵁ U)).hom
    (whiskerRight_app_tmulRight P a (g.pullbackSections (functional M) U φ) x)).trans ?_
  rw [e]
  exact pull_pair_value g M U φ d
end

section
/-! Paper I, Proposition 2.6. The actual sheaf morphism on the ambient scheme. -/
variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))] (I : X.IdealSheafData)

/-- The tangent sheaf of X over R. -/
abbrev tangent (X : Scheme.{u}) [X.Over (Spec (.of R))] : X.Modules :=
  functional (X.relativeDifferentials R)

/-- The map in (2.2) before taking cohomology. The target agrees
with the dual of the conormal line in the extension sequence. -/
def normalMap : tangent R X ⟶ (pushforward I.subschemeι).obj (normal I) :=
  transpose I.subschemeι (X.relativeDifferentials R) (conormal I) (I.conormalMap R)

def act {U : X.Opens} (θ : Γ(tangent R X, U)) (a : Γ(X,U)) : Γ(X,U) :=
  value (X.relativeDifferentials R) θ ((X.universalDerivation R).d a)

/-- On every open and every ideal section the normal component
is θ(f) restricted to the closed subscheme. -/
theorem normalMap_value (U : X.Opens) (θ : Γ(tangent R X, U)) (s : Γ(I.sheaf, U)) :
    value (conormal I) ((normalMap R I).app U θ)
        (I.subschemeι.pullbackSections I.sheaf U s) =
      I.subschemeι.app U (act R θ (I.sheafι.app U s)) :=
  transpose_value I.subschemeι (X.relativeDifferentials R) (conormal I)
    (I.conormalMap R) U θ _ _ (I.conormalMap_app_pullbackSections R U s)
end

end
end EPI.Incidence.NormalDirections.Tangent
