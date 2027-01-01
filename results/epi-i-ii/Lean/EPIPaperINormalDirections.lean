import EPIPaperIActualBoundaryArcs

/-! Transport of the two independent contact orders and all the
tangent coordinates to specified obstruction spaces. -/
namespace EPI.Incidence.Coble.SmoothingWithArcs
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
universe u
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.SmoothFiber EPI.Incidence.Coble.NormalBase
open EPI.Incidence.Coble.ParameterOpen EPI.Incidence.Coble.CommonOpen
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Crossing EPI.Incidence.Coble.CenterMeet
open EPI.Incidence.Coble.CurveField EPI.Incidence.Coble.MarkedSlice
open EPI.Incidence.Coble.IntegralSpecialization EPI.Incidence.Coble.Cusp
open EPIShared.ActualAtSitesMatrix BiranII Module
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K]

open TwoWeights ShortContact


open CentralJets EPI.Directional

open EPI.ActualNormalConnecting Transverse


def Directions (v : Ten → K × K) (f s : Bin K)
    {U V : Type u} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    (x : LocalData K →ₗ[K] U) (y : LocalData K →ₗ[K] V) : Prop :=
  ∃ (g : U ≃ₗ[K] Coker v fast) (h : V ≃ₗ[K] Coker v slow),
    (∀ z, g (x z) = obstruction v fast z) ∧
    (∀ z, h (y z) = obstruction v slow z) ∧
    SplitOnMotion v f s x y ∧
    ∀ τ : Fin 4 ↪ Ten,
      (∃ e : Slice K τ ≃ₗ[K] K × U × V,
        ∀ z, (e z).2 = simultaneous f s x y z.val) ∧
      ∃ (C : Germ.Chart) (k : Ten × Fin 2) (S : Columns K),
        C.four = τ ∧ Adapted v f s C k S ∧
        ∀ (q p : ℕ) (hq : 0 < q) (hp : 0 < p) (F : U) (G : V),
          ∃! W, ContactOrders v f s C k S q p (g F) (h G) W ∧
            SpecializesAll v (Germ.marksOf W) ∧ LinkedAll v f s W hq hp

variable {e : FieldOfDefinition →+* K}
  {v : Ten → Geometric K × Geometric K} {f s : Bin (Geometric K)}
  {P : Fin 2 → Geometric K} {Z : FastContacts.Family e v f}

theorem directions_on (h : LocalModel e v f s P Z)
    {U V : Type u} [AddCommGroup U] [Module (Geometric K) U]
    [AddCommGroup V] [Module (Geometric K) V]
    {x : LocalData (Geometric K) →ₗ[Geometric K] U}
    {y : LocalData (Geometric K) →ₗ[Geometric K] V}
    (g : U ≃ₗ[Geometric K] Coker v fast) (l : V ≃ₗ[Geometric K] Coker v slow)
    (gx : ∀ z, g (x z) = obstruction v fast z)
    (ly : ∀ z, l (y z) = obstruction v slow z) :
    Directions v f s x y := by
  obtain ⟨_,_,_,a,b,t⟩ := on_smoothing h
  refine ⟨g,l,gx,ly,split_motion h.onto a b g l gx ly,fun τ => ?_⟩
  obtain ⟨C,k,S,r,hS,arc⟩ := t τ
  exact ⟨frame_coordinates τ (h.slice τ) (h.dimensions τ).2 g l gx ly,
    C,k,S,r,hS,fun q p hq hp F G => arc q p hq hp (g F) (l G)⟩

theorem directions_transport (h : LocalModel e v f s P Z)
    {U V R S : Type u} [AddCommGroup U] [Module (Geometric K) U]
    [AddCommGroup V] [Module (Geometric K) V]
    [AddCommGroup R] [Module (Geometric K) R]
    [AddCommGroup S] [Module (Geometric K) S]
    {x : LocalData (Geometric K) →ₗ[Geometric K] U}
    {y : LocalData (Geometric K) →ₗ[Geometric K] V}
    (g : U ≃ₗ[Geometric K] Coker v fast) (l : V ≃ₗ[Geometric K] Coker v slow)
    (gx : ∀ z, g (x z) = obstruction v fast z)
    (ly : ∀ z, l (y z) = obstruction v slow z)
    (a : U ≃ₗ[Geometric K] R) (b : V ≃ₗ[Geometric K] S) :
    Directions v f s (a.toLinearMap.comp x) (b.toLinearMap.comp y) :=
  directions_on h (a.symm.trans g) (b.symm.trans l)
    (fun z => (congrArg g (a.symm_apply_apply (x z))).trans (gx z))
    (fun z => (congrArg l (b.symm_apply_apply (y z))).trans (ly z))

end
end EPI.Incidence.Coble.SmoothingWithArcs
