import EPIPaperICommonSymmetricAtlas

/-! From the finite central test to actual W. The atlas and affine frame are fixed once, so different powers and contact orders share them. -/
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

include a₀ in
theorem central_lifts (w : space Y D s σ q p a c m) :
    ∃! t : sections K j π I (order q p a c) m L.obj,
      coords E.ref.affine E.ref.pair E.ref.twist t.val = E.φ ∘ w.val :=
  continue_form K a₀ E.inside (mono_order p q a c) _ (read_order E.φ (res f s) _
    E.cross a c q p w.property.1.2) (continues_space E w)

include a₀ E in
theorem central_vanish
    (h : sections K j π I (order q p a c) m L.obj = ⊥) :
    space Y D s σ q p a c m = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro w hw
  obtain ⟨t,k,_⟩ := central_lifts a₀ E (show space Y D s σ q p a c m from ⟨w,hw⟩)
  have ht := (Submodule.eq_bot_iff _).mp h t.val t.property
  rw [ht] at k
  change coords E.ref.affine E.ref.pair E.ref.twist (0 : Γ(symPow V m ⊗ L.obj,⊤)) = E.φ ∘ w at k
  simp only [coords,map_zero] at k
  funext i
  apply E.faithful
  exact (congrFun k i).symm.trans (map_zero E.φ).symm

include a₀ in
theorem central_top {x : Coord f} (h : x ∈ CentralJets.output Y D s σ q p a c) :
    ∃ t : sections K j π I (order q p a c) a L.obj,
      coords E.ref.affine E.ref.pair E.ref.twist t.val (Fin.last a) =
        E.φ ((res f s)^c * x) := by
  obtain ⟨w,r,b⟩ := h
  obtain ⟨t,k,_⟩ := central_lifts a₀ E (show space Y D s σ q p a c a from ⟨w,r⟩)
  exact ⟨t,(congrFun k (Fin.last a)).trans (congrArg E.φ b)⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
