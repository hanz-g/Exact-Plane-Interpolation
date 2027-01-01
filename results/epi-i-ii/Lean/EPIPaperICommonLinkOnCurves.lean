import EPI.TailLinked
import EPIPaperICommonFiniteArc
import EPIPaperICommonRestrictionKernel

/-! The slow choice is fixed before restricting its inverse image to the fast curve. -/
namespace EPI.Incidence.Coble.TwoWeights.Disk
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open AlgebraicGeometry.Scheme.Modules
open ProjectiveMarks BlowCenter BlowBase Hartogs
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open BiranII Module IntegralSpecialization
open Bridge Seam Smoothing MarkedSlice PowerSeries
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
attribute [local instance] Hartogs.over
variable {K : Type u} [Field K] {b : Ten → PowerSeries K × PowerSeries K}
variable (e : Function.Injective (centres b)) {D T A B : Div} {x y : coeffRing K} {q p a c w : ℕ}

open CentralJets Cusp Germ MarkedCharts

attribute [local instance 2100] Field.toCommRing
variable {v : Ten → K × K} {W : Variables → PowerSeries K} {f s : Bin K}
  {r : TestRow fast → K} {l : TestRow slow → K}

open EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Incidence.Coble.Transverse EPI.Incidence.Coble.Normal
variable {H : Germ.Chart} {k : Ten × Fin 2} {J : Columns K}
variable {U : Coker v fast} {V : Coker v slow}

open EPI.ActualNormalConnecting
open BinaryFrame (OnDivisor Wspace LineFrame target obey along)
attribute [local instance] overClosed

variable {i : Function.Injective v} {C : Realized K (strict v fast)}
    {G : Realized K (strict v slow)} {X : Actual v fast f} {Y : Actual v slow s}
    [IsIntegral C.ideal.subscheme] [IsIntegral G.ideal.subscheme]


variable {g : C.group → Coker v fast} {l' : G.group → Coker v slow}
  (F : Readings i C G X s g) (S : Readings i G C Y f l')
  (R : C.rows) (N : G.rows)



def FastTest (D T : Div) (q p a c : ℕ) (ef : ℤ) : Prop :=
  let φ := (along C (strict v T)).domRestrict (S.pass N D T p q c a)
  min (finrank K (LinearMap.range φ) : ℤ) ef ≤
    finrank K (LinearMap.range (((F.charts (C.cls R) D T).subspace R q p a c).mkQ.comp φ))

theorem link_on_curves (nf : ¬ f ∣ s) (ns : ¬ s ∣ f) (d : 0 ≤ T.1) {ef : ℤ}
    (h : FastTest F S R N D T q p a c ef) :
    (finrank K (commonResidual F S R N D T q p a c) : ℤ) ≤
      max (h0 v (T-fast) : ℤ)
        (h0 v (T-slow) + (finrank K ((S.charts (G.cls N) D T).subspace N p q c a) : ℤ) - ef) := by
  have : Module.Finite K Γ(strict v T,⊤) := Module.Finite.equiv (planeEquiv i T).symm
  let U := (F.charts (C.cls R) D T).subspace R q p a c
  let B := (S.charts (G.cls N) D T).subspace N p q c a
  have fb : Module.Finite K B := ((S.charts (G.cls N) D T).rank_top N ns p q c a).1
  let P := commonResidual F S R N D T q p a c
  have y := EPI.Tail.linked_bound (K:=K) (X:=↥P) (V:=↥Γ(strict v T,⊤))
    P.subtype (along C (strict v T)) (along G (strict v T)) U B
    P.subtype_injective (fun x => x.property.1) (fun x => x.property.2)
    (ts:=finrank K B) (es:=0) (ef:=ef) (sub_zero _).symm.le h
  rw [add_zero,(F.charts (C.cls R) D T).dim_kernel nf d,
    (S.charts (G.cls N) D T).dim_kernel ns d] at y
  exact y

end
end EPI.Incidence.Coble.TwoWeights.Disk
