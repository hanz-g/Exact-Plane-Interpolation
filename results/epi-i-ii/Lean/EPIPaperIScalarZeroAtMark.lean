import EPIPaperIScalarPoleModelOverTrait

/-! Vanishing at the geometric point gives a zero residue in a frame on any prescribed neighbourhood after shrinking it. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open TauCeti Hartogs Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic EPI.Elliptic.Scalar
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {m : ℕ} {M L P : InvertibleSheaf X}
    {K : Type u} [Field K] [X.Over (Spec (.of K))]
    {I : X.IdealSheafData} (c : LineAtlas K I P M L)
attribute [local instance] openAlgebra

variable {U : X.Opens} {T : X.Modules} {r : ℕ}

open EPI.Elliptic.ProductTest EPI.Elliptic.TateLine
open scoped Pointwise
variable {i j x d N : ℕ} {S : Type*} [Field S] [Algebra K S]
open TauCeti.AlgebraicGeometry.LineBundleClass (mk)
open Module
open EPI.Elliptic.MarkedCubic
variable {E H J : InvertibleSheaf X}
open Branch Lift
variable (p : RationalSection K I) [IsSeparated (X ↘ Spec (.of K))]
    {t : Γ(E.obj,⊤)}
local notation "ξ" => p.x (IsLocalRing.closedPoint K)
open TauCeti.AlgebraicGeometry

theorem local_zero_at_mark (ht : ξ ∉ E.obj.nonvanishingLocus t) (u : ξ ∈ U) :
    ∃ (V : X.Opens) (_ : V ≤ U) (w : (I.support : Set X) ⊆ V)
      (g : LineFrame E.obj V), p.residue w (g.read t) = 0 := by
  obtain ⟨W,j,b⟩ := Scheme.Modules.exists_mem_trivialization E.obj ξ
  let e := Scheme.Modules.trivializationGenerator E.obj j
  have he : E.obj.nonvanishingLocus e = W :=
    Scheme.Modules.nonvanishingLocus_trivializationGenerator j
  let f := atGenerator e he
  have y := p.contains (U:=W) b
  have h : ξ ∉ X.basicOpen (f.read t) := by
    have a := Scheme.Modules.basicOpen_eq_inf_nonvanishingLocus W.leTop t he.ge
      ((f.read_eq t _).mp rfl).symm
    rw [a]
    exact fun r => ht r.2
  have k : p.residue y (f.read t) = 0 := by
    have r (v : Copies.SpecOf K) : p.x v = ξ :=
      congrArg p.x (Subsingleton.elim (α:=PrimeSpectrum K) _ _)
    have l := p.x.basicOpen_appLE_eq_bot r (p.full y) h
    have m := (AlgebraicGeometry.basicOpen_eq_bot_iff _).mp l
    exact (congrArg (fun a => (Scheme.ΓSpecIso (.of K)).hom a) m).trans
      (map_zero (Scheme.ΓSpecIso (.of K)).hom.hom)
  have s : ξ ∈ W ⊓ U := ⟨b,u⟩
  let i : W ⊓ U ⟶ W := homOfLE inf_le_left
  refine ⟨W ⊓ U,inf_le_right,p.contains s,f.restrict i,?_⟩
  rw [LineFrame.restrict_value,residue_restrict p y,k]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
