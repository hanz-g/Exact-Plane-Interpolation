import EPIPaperICommonFiniteArc

/-! Fix all top tests independently on each curve. Every choice of classes and positive orders then gives one disk valid for all comparisons. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open IsLocalRing MarkedSlice
open scoped KaehlerDifferential

open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Transverse EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.Bridge
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open EPI.ExtRow EPI.ExtRow.Thickening
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPI.PolynomialJet
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}

open EPI.Incidence.Coble.Hartogs EPI.Incidence.Coble.ProjectiveMarks
open EPI.Incidence.Coble.PlaneBase EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.TangentBase (Family Reduction)
attribute [local instance] Hartogs.over
variable {R : Type u} [CommRing R]

open EPI.Incidence.Coble.FiberEquation (curve)
open EPI.Incidence.Coble.LocalDisk (LocalModel)
open EPI.Incidence.Coble.SectionCurve (Numerical)
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FastCurve
attribute [local instance 2100] Field.toCommRing

open MarkedSmooth (Charts BothRows obstruction both_rows)


open SmoothingWithArcs CentralJets
attribute [local instance] overClosed

open ArcDifference EPI.Directional ShortContact
open Disk (Readings AllLevels TestedArc)

variable {C : Realized K (Hartogs.strict v fast)} {B : Realized K (Hartogs.strict v slow)}
  {i : Function.Injective v} {X : Actual v fast f} {Y : Actual v slow s}
  {g : C.group ≃ₗ[K] Coker v fast} {l : B.group ≃ₗ[K] Coker v slow}


def Prescribed {g : C.group → Coker v fast} {l : B.group → Coker v slow}
    (F : Readings i C B X s g) (S : Readings i B C Y f l) : Prop :=
  ∀ τ : Fin 4 ↪ Ten, ∃ (a : Slice K τ →ₗ[K] K) (H : Germ.Chart) (k : Ten × Fin 2) (J : Columns K),
    H.four = τ ∧ Adapted v f s H k J ∧
    ∀ (R : C.rows) (N : B.rows) (q p : ℕ) (hq : 0 < q) (hp : 0 < p),
      ∃ W, TestedArc i X Y H k J hq hp (g (C.cls R)) (l (B.cls N)) W ∧
        (∀ W', TestedArc i X Y H k J hq hp (g (C.cls R)) (l (B.cls N)) W' → W' = W) ∧
        AllLevels F S R N W q p ∧
        ∀ c : K, ∃! z : Slice K τ, a z = c ∧ fastTest W q z.val ∧ slowTest W p z.val

variable [IsIntegral C.ideal.subscheme] [IsIntegral B.ideal.subscheme]

theorem prescribe [Infinite K] (cop : IsRelPrime f s)
    {Z : Scheme.{u}} {j : Surface (Hartogs.coordinates v) ⟶ Z}
    (d : Motion K → Direction j)
    (P : LiftedLine d (Hartogs.strict v fast)) (Q : LiftedLine d (Hartogs.strict v slow))
    (gx : ∀ w, g (familyClass d P C w) = differential v fast f w)
    (ly : ∀ w, l (familyClass d Q B w) = differential v slow s w)
    (h : ConormalTests C B d P Q g l i X Y)
    (F : Readings i C B X s g) (S : Readings i B C Y f l) :
    Prescribed F S := by
  intro τ
  obtain ⟨a,H,k,J,h₀,b,t⟩ := h τ
  refine ⟨a,H,k,J,h₀,b,fun R N q p hq hp => ?_⟩
  obtain ⟨W,⟨r,x₀,y₀,z⟩,u⟩ := t R N q p hq hp
  refine ⟨W,r,?_,r.all_levels F S R N cop,z⟩
  intro W' h'
  have x (w : Motion K) : fastTest W' q w ↔ familyClass d P C w = C.cls R := by
    rw [(detect b h'.contacts hq hp w).1,←gx,g.injective.eq_iff]
  have y (w : Motion K) : slowTest W' p w ↔ familyClass d Q B w = B.cls N := by
    rw [(detect b h'.contacts hq hp w).2,←ly,l.injective.eq_iff]
  apply u W'
  refine ⟨h',x,y,?_⟩
  simp only [x₀,y₀] at z
  simpa only [x,y] using z

end
end EPI.Incidence.Coble.TwoWeights.Lift
