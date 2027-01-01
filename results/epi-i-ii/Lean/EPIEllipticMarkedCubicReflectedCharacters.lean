import EPIEllipticMarkedCubicOldClassTransport

/-! The two normalized functions are multiplicative under subtraction of arbitrary old classes, also at negative multiplicities. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open EPI.Incidence EPI.Incidence.Marked EPI.Incidence.Coble
open EPI.Incidence.Coble.FirstNormalNativeConductor EPI.Incidence.Coble.FirstNormalNativeLine
open FastCurve Finset
variable {K : Type*} [Field K] (e : Fld →+* K)


def planeCharacter (B : Coble.Div) : Bool → K :=
  oldFrame e B.1 (fun i => B.2 (indexOf i))

def quotientCharacter (B : Coble.Div) : Bool → K := bridgeFrame e (-Kdot B)

theorem planeCharacter_sub (B C : Coble.Div) :
    planeCharacter e (B-C) = planeCharacter e B / planeCharacter e C := by
  ext i
  simp only [planeCharacter,oldFrame,Pi.div_apply,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,
    zpow_sub₀ (plane_value_ne e i),zpow_sub₀ (pair_value_ne e i _),Finset.prod_div_distrib]
  rw [div_div_div_comm]

theorem quotientCharacter_sub (B C : Coble.Div) :
    quotientCharacter e (B-C) = quotientCharacter e B / quotientCharacter e C := by
  have h : -Kdot (B-C) = -Kdot B - -Kdot C := by
    simp [Kdot, sub_eq_add_neg,add_comm]
  ext i
  exact (congrArg (fun k : ℤ => bridgeValue e i ^ k) h).trans (zpow_sub₀ (bridge_value_ne e i) _ _)

end
end EPI.Elliptic.MarkedCubic
