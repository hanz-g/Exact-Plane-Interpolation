import EPIPaperIComplexFourOne

/-! Common endpoint of the two geometric rank estimates of I §§5–8. -/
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

open AlgebraicGeometry.Scheme.Modules
open EPI.PolynomialJet
open BiranII.NativeStandardProjectivePlaneIntegral

open TangentBase (ConormalPair conormal_pair)

open Germ
open EPI.Mixed Filter Topology

variable {v : Ten → K × K} {f s : Bin K}
variable {X : Actual v fast f} {Y : Actual v slow s}
variable {D : Div} {P : Powers} {z : ℚ}
variable {m : TenOrders} {d : ℕ} {σ : Equiv.Perm Ten}

open EPI.Tail (floorSum)

def slowNeed (D : Div) (P : Powers) (z : ℚ) := slowLoss D P.a P.b (floorSum P.b z)
def fastNeed (D : Div) (P : Powers) (z : ℚ) := fastLoss D P.a (floorSum P.b z)

structure Ranks (X : Actual v fast f) (Y : Actual v slow s) (D : Div)
    (P : Powers) (z : ℚ) : Prop where
  elliptic : SlowChoice Y D f z.den z.num.toNat P.a.toNat P.b.toNat
    (pair (residual D P) slow) (slowNeed D P z)
  genus_two : FastChoice X D (residual D P) s z.den z.num.toNat P.a.toNat P.b.toNat
    (fastNeed D P z)

theorem ready_upper (h : Ready v D P z) :
    Target v (residual D P) (fastNeed D P z) (slowNeed D P z)
      (pair (residual D P) slow) ≤ max 0 (euler D) := by
  have := h.contact.left
  have := h.contact.right
  have e := loss_sum D P.a.toNat P.b.toNat (floorSum P.b z)
  rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)] at e
  apply target_euler e
  · rw [← e]; exact h.delta.1.le
  · rw [← e]; exact h.delta.2.le
  · exact le_of_eq h.actual.1
  · exact le_of_eq h.actual.2

theorem Ranks.attainment [Infinite K] (g : Ranks X Y D P z) (a : Ready v D P z)
    (e : planeData (m ∘ σ) d = D)
    (o : OnOneSurface v f s) (pr : Prime f) (sep : ¬ f ∣ s) :
    attains X Y m d := by
  obtain ⟨H,k,M,_,t,_⟩ := o.2.2.2.2.2 (Fin.castLEEmb (by decide : 4 ≤ 10))
  have ha : 0 < P.a.toNat := by have := a.contact.left; omega
  have hb : 0 < P.b.toNat := by have := a.contact.right; omega
  obtain ⟨l,u,y⟩ := slow_first X Y D t pr sep z.den_pos a.contact.numerator.1 ha hb
    rfl a.degree.1 a.degree.2 g.elliptic g.genus_two
  exact plane_attains X Y e z.den_pos a.contact.numerator.1 ha hb u l (y.trans (ready_upper a))

end
end EPI.Incidence.Coble.SmoothingWithArcs
