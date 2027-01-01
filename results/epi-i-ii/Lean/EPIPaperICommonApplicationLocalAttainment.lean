import EPIPaperICommonApplicationOrdinaryPair

/-! The central inequalities give an attaining pair of rows for the labelled plane system. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber SmoothingWithArcs
open Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse Cusp
open EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
open EPI.Mixed EPI.Elliptic EPI.Directional ShortContact
open Filter Topology BiranII BinaryFrame Module
open Disk Branch CentralJets
attribute [local instance] BinaryFrame.row_coherent
variable {C : Realized K (strict v fast)} {G : Realized K (strict v slow)}
  {X : Actual v fast f} {Y : Actual v slow s}
  {i : Function.Injective v} {D : Div} {P : Powers} {z : ℚ} {m : ℝ}
variable {g : C.group → Coker v fast} {l : G.group → Coker v slow}
    (F : Readings i C G X s g) (S : Readings i G C Y f l)
    (R : C.rows) (N : G.rows)
open EPI.MovingZero
open FastCurve Smoothing Seam MarkedSlice IntegralSpecialization
open EPI.Incidence.Image
variable {T : Div} {q p a c e : ℕ}

theorem local_attainment [CharZero K] [Infinite K]
    (r : Ready v D P z) (h : LocalPair X Y D P z)
    {n : TenOrders} {d : ℕ} {σ : Equiv.Perm Ten} (e : planeData (n ∘ σ) d = D)
    (o : OnOneSurface v f s) (pr : Prime f) (sep : ¬ f ∣ s) :
    attains X Y n d := by
  have cop : IsRelPrime f s := pr.irreducible.isRelPrime_iff_not_dvd.mpr sep
  have a : 0 < P.a.toNat := by have := r.contact.left; omega
  have b : 0 < P.b.toNat := by have := r.contact.right; omega
  obtain ⟨t,⟨j,k⟩,g⟩ := h
  obtain ⟨w,x,y⟩ := image_rank cop a g
  rw [Int.toNat_of_nonneg (show 0 ≤ fastNeed D P z from r.fast_rank.1.le)] at y
  obtain ⟨_,_,_,_,u,_⟩ := o.2.2.2.2.2 (Fin.castLEEmb (by decide : 4 ≤ 10))
  have m := central_target X Y D w t u pr sep z.den_pos r.contact.numerator.1 a b
    (T:=EPI.Mixed.residual D P) rfl r.degree.1 r.degree.2 x j k y
  exact plane_attains X Y e z.den_pos r.contact.numerator.1 a b w t (m.trans (ready_upper r))


end
end EPI.Incidence.Coble.TwoWeights.Applications
