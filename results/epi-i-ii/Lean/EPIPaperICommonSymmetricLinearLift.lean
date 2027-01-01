import EPIPaperICommonSymmetricFinite

/-! The unique continuation of the coefficient vector on the reference chart is an injective linear map. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {D V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {M L : InvertibleSheaf X} {j : 𝟙_ X.Modules ⟶ V} {π : V ⟶ M.obj} {z : j ≫ π = 0}
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal FastCurve EPIOneMarkedRees EPI.PolynomialJet
open EPIShared.ActualAtSitesMatrix BiranII Bridge Smoothing Seam MarkedSlice
open CentralJets PlaneBlowup
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K} {D A : Div}
variable {Y : Actual v A f} {σ : TestRow A → K} {q p a c : ℕ} {I : X.IdealSheafData}
variable [X.Over (Spec (CommRingCat.of K))] [IsIntegral X] [V.IsQuasicoherent]
variable (a₀ : (ShortComplex.mk j π z).ShortExact) (E : Atlas j π L.obj I Y D s σ)



def BaseLinear (E : Atlas j π L.obj I Y D s σ) : Prop :=
  ∀ (k : K) (x : Coord f), E.φ (k • x) =
    X.presheaf.map E.ref.domain.leTop.op (baseRingToGlobalSections K X k) * E.φ x

include a₀ in
theorem linear_lift (r : BaseLinear E) (q p a c m : ℕ) :
    ∃ g : space Y D s σ q p a c m →ₗ[K] sections K j π I (order q p a c) m L.obj,
      Function.Injective g ∧ ∀ w, coords E.ref.affine E.ref.pair E.ref.twist (g w).val =
        E.φ ∘ w.val := by
  let P := space Y D s σ q p a c m
  let W := sections K j π I (order q p a c) m L.obj
  have t (w : P) := central_lifts a₀ E w
  let g := fun w : P => (t w).choose
  have e := fun w : P => (t w).choose_spec.1
  have u := fun w : P => (t w).choose_spec.2
  let G : P →ₗ[K] W := {
    toFun := g
    map_add' := by
      intro x y
      apply Eq.symm
      apply u (x+y)
      change coords _ _ _ ((g x).val + (g y).val) = _
      have c₀ : coords E.ref.affine E.ref.pair E.ref.twist ((g x).val + (g y).val) =
          coords E.ref.affine E.ref.pair E.ref.twist (g x).val +
          coords E.ref.affine E.ref.pair E.ref.twist (g y).val := by simp only [coords,map_add]
      rw [c₀,e,e]
      funext i
      exact (map_add E.φ (x.val i) (y.val i)).symm
    map_smul' := by
      intro k x
      apply Eq.symm
      apply u (k • x)
      change coords _ _ _ (baseRingToGlobalSections K X k • (g x).val) = _
      rw [coords_smul,e]
      funext i
      exact (r k (x.val i)).symm }
  refine ⟨G,?_,e⟩
  intro w t h
  apply Subtype.ext
  funext i
  apply E.faithful
  exact congrFun ((e w).symm.trans ((congrArg
    (fun z : W => coords E.ref.affine E.ref.pair E.ref.twist z.val) h).trans (e t))) i

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
