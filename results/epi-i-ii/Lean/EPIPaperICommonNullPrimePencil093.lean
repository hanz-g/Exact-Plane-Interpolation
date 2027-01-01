import EPIPaperICommonNullPrimeCurves093
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.ProperIntersection
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.CanonicalSection
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic

/-! Paper I, Lemma 4.2. The complete pencil is generated on the scheme by its two actual Cartier members. -/

namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
universe u
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal Cusp
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open ProjectiveMarks BlowCenter CentreCohomology Hartogs BlowBase
open TwoWeights.Lattice
attribute [local instance] Hartogs.over MvPolynomial.gradedAlgebra
open Scheme.IdealSheafData TopologicalSpace Order
open EPI.PolynomialJet Bridge IntegralFiber
open Copies (SpecOf)
open TauCeti.AlgebraicGeometry (CodimensionOnePoint)
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.MarkedSlice
open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Image

open TauCeti.AlgebraicGeometry (SchemeWeilDivisor)
open TauCeti.AlgebraicGeometry (projectiveLine)
attribute [local instance] overClosed

section
/-! Translate orthogonality of different classes into disjoint supports of their prime curves. -/
variable {k : Type u} [Field k] {w : Ten → k × k} (i : Function.Injective w)

theorem codim_disjoint {x y : CodimensionOnePoint (general w)}
    {A B : Div} (h : divisor (codim_cartier i x) = signed i A)
    (g : divisor (codim_cartier i y) = signed i B)
    (ne : A ≠ B) (a : pair A B = 0) :
    Disjoint (closureIdeal x).support (closureIdeal y).support := by
  have : AlgebraicGeometry.IsNoetherian (general w) := noetherian_ten w
  have : IsIntegral (general w) := integral (separate i)
  have : ∀ u : general w, UniqueFactorizationMonoid ((general w).presheaf.stalk u) :=
    factorial_ten i
  have : (general w).IsProjectiveOver k := projective (coordsOf w)
  have d : x ≠ y := by
    rintro rfl
    exact ne (signed_injective i (h.symm.trans g))
  have u : closure {x.val} ∩ closure {y.val} = ∅ := by
    apply (classIntersectionNumber_primeDivisorClass_eq_zero_iff (X:=general w) k (dimension (separate i)).le d).mp
    rw [LineBundleClass.primeDivisorClass_def,LineBundleClass.primeDivisorClass_def]
    change classIntersectionNumber k (general w) (divisor (codim_cartier i x))
      (divisor (codim_cartier i y)) = 0
    rw [h,g,signed_intersection,a]
  rw [disjoint_iff]
  exact Closeds.ext (by simpa only [Closeds.coe_inf,closureIdeal,coe_support_vanishingIdeal,
    Closeds.coe_mk,Closeds.coe_bot] using u)
end

section
/-! The Cartier members twice F and the sum E plus R have empty intersection. -/
variable {k : Type u} [Field k] {w : Ten → k × k} (i : Function.Injective w)

theorem distinct_by_Kdot {A B : Div} (h : Kdot A ≠ Kdot B) : A ≠ B :=
  fun e => h (congrArg Kdot e)

theorem pencil_supports {x y r : CodimensionOnePoint (general w)}
    {F : Div} (u : Null F)
    (h : divisor (codim_cartier i x) = signed i F)
    (g : divisor (codim_cartier i y) = signed i (F+Coble.canonical))
    (t : divisor (codim_cartier i r) = signed i (F-Coble.canonical)) :
    Disjoint (closureIdeal x * closureIdeal x).support (closureIdeal y * closureIdeal r).support := by
  rw [support_mul,support_mul,sup_idem,disjoint_sup_right]
  constructor
  · exact codim_disjoint i h g (distinct_by_Kdot (by rw [u.orth,u.shifted_k]; decide))
      (by rw [add_pair,← Coble.norm,← Kdot,u.square,u.orth,zero_add])
  · exact codim_disjoint i h t
      (distinct_by_Kdot (by rw [u.orth,k_sub,u.orth,canonical_k]; decide))
      (by rw [sub_eq_add_neg,add_pair,neg_pair,← Coble.norm,← Kdot,u.square,u.orth]; decide)
end

section
/-! Keep the two actual Cartier sums in the same system. -/
variable {X : Scheme.{u}} {I J : X.IdealSheafData}

theorem divisor_sum (c : I.IsEffectiveCartier) (d : J.IsEffectiveCartier) :
    divisor (TauCeti.isEffectiveCartier_mul c d) = divisor c * divisor d := by
  rw [divisor,LineBundleClass.mk_toInvertibleSheaf_mul,mul_inv]
end

section
/-! The two sections generate the line bundle at every scheme point. -/
variable {X : Scheme.{u}} {I J : X.IdealSheafData} {L : InvertibleSheaf X}

theorem member_nonvanishing (c : I.IsEffectiveCartier) (e : divisor c = mk L) :
    ∃ a : Γ(L.obj,⊤), L.obj.nonvanishingLocus a = I.support.compl := by
  rw [divisor,LineBundleClass.inv_mk,mk_eq_mk_iff] at e
  obtain ⟨t⟩ := e
  have v : I.sheaf.dual = c.toInvertibleSheaf.dual.obj := by
    rw [InvertibleSheaf.dual_obj,IsEffectiveCartier.toInvertibleSheaf_obj]
  let u : (I.sheaf.dual : X.Modules) ≅ L.obj := eqToIso v ≪≫ t
  have := c.isInvertible_dual_sheaf
  exact ⟨Scheme.Modules.Hom.app u.hom ⊤ I.dualSheafSection,(Scheme.Modules.nonvanishingLocus_hom_app u
    I.dualSheafSection).trans c.nonvanishingLocus_dualSheafSection⟩

theorem free_of_members (c : I.IsEffectiveCartier) (d : J.IsEffectiveCartier)
    (e : divisor c = mk L) (f : divisor d = mk L) (g : Disjoint I.support J.support) :
    L.IsGloballyGenerated := by
  obtain ⟨s,hs⟩ := member_nonvanishing c e
  obtain ⟨t,ht⟩ := member_nonvanishing d f
  intro x
  by_cases h : x ∈ I.support
  · refine ⟨t,?_⟩
    rw [ht]
    intro k
    have a : x ∈ I.support ⊓ J.support := ⟨h,k⟩
    rw [g.eq_bot] at a
    exact a
  · exact ⟨s,by rw [hs]; exact h⟩
end

section
/-! Both members in the complete system and generation over every point. -/
variable {k : Type u} [Field k] {w : Ten → k × k} (i : Function.Injective w)
variable {F : Div} {x y r : CodimensionOnePoint (general w)}

/-- The complete pencil on the scheme, with the two named effective
Cartier members. No choice of equations on the plane remains in this
description. -/
def FreeDouble (i : Function.Injective w) (F : Div)
    (x y r : CodimensionOnePoint (general w)) : Prop :=
  betti k (signed i (F+F)) 0 = 2 ∧
  divisor (TauCeti.isEffectiveCartier_mul (codim_cartier i x) (codim_cartier i x)) =
    signed i (F+F) ∧
  divisor (TauCeti.isEffectiveCartier_mul (codim_cartier i y) (codim_cartier i r)) =
    signed i (F+F) ∧
  Disjoint (closureIdeal x * closureIdeal x).support (closureIdeal y * closureIdeal r).support ∧
  ∀ L : InvertibleSheaf (general w), mk L = signed i (F+F) →
    L.IsGloballyGenerated ∧ Module.finrank k Γ(L.obj,⊤) = 2

theorem free_double (u : Null F) (h : divisor (codim_cartier i x) = signed i F)
    (g : divisor (codim_cartier i y) = signed i (F+Coble.canonical))
    (t : divisor (codim_cartier i r) = signed i (F-Coble.canonical))
    (n : h0 w (F+F) = 2) : FreeDouble i F x y r := by
  have hd : 0 ≤ (F+F).1 := add_nonneg u.degree.le u.degree.le
  rw [h0_eq hd,Coble.sections,EPI.PolynomialJet.system_dimension] at n
  have m := (signed_sections i (F+F) hd).trans n
  have a : divisor (TauCeti.isEffectiveCartier_mul (codim_cartier i x) (codim_cartier i x)) =
      signed i (F+F) := by rw [divisor_sum (codim_cartier i x) (codim_cartier i x),h,signed_add]
  have b : divisor (TauCeti.isEffectiveCartier_mul (codim_cartier i y) (codim_cartier i r)) =
      signed i (F+F) := by
    rw [divisor_sum (codim_cartier i y) (codim_cartier i r),g,t,← signed_add,add_comm (F+Coble.canonical),subtract_canonical]
  have p := pencil_supports i u h g t
  refine ⟨m,a,b,p,fun L e => ⟨free_of_members _ _ (a.trans e.symm) (b.trans e.symm) p,?_⟩⟩
  rw [← betti_zero,e,m]
end

end
end EPI.Incidence.Coble.GeometricNef
