import EPIPaperIActualVelocitySelection

/-! A single implication on extension of sections determines both
coordinates, hence both conormal classes in the same marked motion. -/
namespace EPI.Incidence.Coble.SmoothingWithArcs
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
universe u w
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

open AlgebraicGeometry.Scheme.Modules
open EPI.PolynomialJet
open BiranII.NativeStandardProjectivePlaneIntegral

variable {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))] {M N : X.Modules}
variable (C : Realized K M) (B : Realized K N)


open EPI.ExtRow EPI.ExtRow.Thickening EPI.ActualNormalConnecting.Realized
variable {v : Ten → K × K} {f s : Bin K}

theorem differentiated_onto
    {U V : Type u} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    {x : LocalData K →ₗ[K] U} {y : LocalData K →ₗ[K] V} (h : Directions v f s x y) :
    Function.Surjective (differential v fast f) ∧
    Function.Surjective (differential v slow s) := by
  obtain ⟨g,l,gx,ly,r,_⟩ := h
  constructor
  · intro z
    obtain ⟨w,hw⟩ := r.2.2.1 (g.symm z,0)
    exact ⟨w,(gx (velocityData f w)).symm.trans
      ((congrArg g (congrArg Prod.fst hw)).trans (g.apply_symm_apply _))⟩
  · intro z
    obtain ⟨w,hw⟩ := r.2.2.1 (0,l.symm z)
    exact ⟨w,(ly (velocityData s w)).symm.trans
      ((congrArg l (congrArg Prod.snd hw)).trans (l.apply_symm_apply _))⟩

variable {Y : Scheme.{u}} {i : X ⟶ Y} [IsClosedImmersion i] {ι : Type w}
  {q : ι → Γ(Y,⊤)} (t : ι → Motion K →ₗ[K] K)
  (gen : i.ker = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range q)))
  (d : Motion K → Direction i) [∀ z, IsClosedImmersion (d z).j]
  (ev : ∀ z, (d z).Evaluates q t z) (P : LiftedLine d M) (Q : LiftedLine d N)

include gen ev in
theorem prescribe_family
    (liftF : ∀ w, extendsIn d P C w → Normal.Lift v fast f w)
    (liftS : ∀ w, extendsIn d Q B w → Normal.Lift v slow s w) :
    let _ := overClosed K C.ideal
    let _ := overClosed K B.ideal
    ∀ (x : LocalData K →ₗ[K] C.group) (y : LocalData K →ₗ[K] B.group),
    Directions v f s x y →
    ∃! e : (C.group ≃ₗ[K] Coker v fast) × (B.group ≃ₗ[K] Coker v slow),
      (∀ w, e.1 (familyClass d P C w) = differential v fast f w) ∧
      (∀ w, e.2 (familyClass d Q B w) = differential v slow s w) ∧
      Prescribes C B v f s (familyClass d P C) (familyClass d Q B) e.1 e.2 := by
  let _ := overClosed K C.ideal
  let _ := overClosed K B.ideal
  dsimp only
  intro x y h
  obtain ⟨u,p⟩ := differentiated_onto h
  obtain ⟨g₀,l₀,_⟩ := id h
  obtain ⟨g,hg,ug⟩ := unique_coordinates t gen d ev P C (differential v fast f) u
    (fun w e => differential_zero.mpr (liftF w e)) ⟨g₀⟩
  obtain ⟨l,hl,ul⟩ := unique_coordinates t gen d ev Q B (differential v slow s) p
    (fun w e => differential_zero.mpr (liftS w e)) ⟨l₀⟩
  exact ⟨(g,l),⟨hg,hl,frame_selects_velocity C B _ _ x y h g l hg hl⟩,
    fun e he => Prod.ext (ug e.1 he.1) (ul e.2 he.2.1)⟩

end
end EPI.Incidence.Coble.SmoothingWithArcs
