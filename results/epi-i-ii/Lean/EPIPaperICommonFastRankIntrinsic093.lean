import EPIPaperICommonWindowAutomaticHypotheses
import EPIPaperICommonApplicationSmallSubspace

/-! I, §6. Intrinsic quotient map, dimensions and adapted complementary tests. -/

namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open EPI.Mixed EPI.Elliptic SmoothingWithArcs Cusp FastCurve
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open Finset Module
universe u
variable {D : Div} {P : Powers} {z : ℚ}

section
/-! The full space of sections of the last quotient on the original curve. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse
open EPI.ActualNormalConnecting
open Filter Topology BiranII BinaryFrame Disk Branch CentralJets
open EPI.MovingZero EPI.Incidence.Image
open CategoryTheory.MonoidalCategory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
attribute [local instance] Hartogs.over overClosed BinaryFrame.row_coherent
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
variable {A : MarkedRows v f s} {Q O : Fin 2 → K}
open LineExtension EPI.NativeSymmetricLineSheaf
open EPI.Incidence.Coble.SectionCurve
open EPI.NativeSymmetricLineGlobalFilteredDivision
variable (A) (R : A.C.rows)

theorem MarkedRows.mark_cartier : A.markAtThree.IsEffectiveCartier := by
  let _ := A.integralF
  let _ := A.smoothF
  exact Lattice.trace_cartier A.meet

abbrev MarkedRows.finalLine (D : Div) (P : Powers) :=
  withMark (conormalBundle A.C.cartier) (A.fastOn D) P.a.toNat A.mark_cartier P.b.toNat

/-- The target H is common to all extensions. It is not restricted to
sections induced by a fixed plane linear system. -/
abbrev MarkedRows.fastH (D : Div) (P : Powers) := Γ((A.finalLine D P).obj,⊤)

theorem MarkedRows.final_degree (hd : Nonnegative D) (a : 0 ≤ P.a) (b : 0 ≤ P.b) :
    (A.finalLine D P).eulerDegree K = pair D fast+9*P.a-P.b := by
  let _ := Disk.curve_proper A.C
  let _ := A.integralF
  let _ := A.smoothF
  have m := Lattice.conormal A.i A.C Lattice.fast_nonneg
  have t := Lattice.trace_degree A.i A.mark_cartier Lattice.fast_nonneg Lattice.slow_nonneg
  have l := Lattice.degree_marked A.i A.C Lattice.fast_nonneg hd
  rw [show pair fast slow = 1 by decide +kernel] at t
  rw [show Coble.norm fast = -9 by decide +kernel] at m
  rw [MarkedRows.finalLine,jet_degree,MarkedRows.fastOn,m,t,l,Int.toNat_of_nonneg a,
    Int.toNat_of_nonneg b]
  ring

theorem MarkedRows.finite_H (D : Div) (P : Powers) : Module.Finite K (A.fastH D P) := by
  let _ := Disk.curve_proper A.C
  let _ := A.integralF
  let _ := A.smoothF
  have r := Scheme.Modules.finite_cohomology_of_isProper K (A.finalLine D P).obj 0
  exact Module.Finite.equiv
    (cohomologyZeroBaseLinearEquiv K _ (A.finalLine D P).obj)

theorem MarkedRows.dimension_H (hd : Nonnegative D) (a : 0 ≤ P.a) (b : 0 ≤ P.b)
    (e : 2 < pair D fast+9*P.a-P.b) :
    (finrank K (A.fastH D P):ℤ) = pair D fast+9*P.a-P.b-1 := by
  let _ := Disk.curve_proper A.C
  let _ := A.integralF
  let _ := A.smoothF
  obtain ⟨_,u⟩ := Lattice.pointed A.meet
  exact (line_rank u A.genusF _ (A.final_degree hd a b) (by norm_num;exact e)).trans (by norm_num;ring)
end

section
/-! The actual last quotient lands in H independently of the extension class. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse
open EPI.ActualNormalConnecting
open Filter Topology BiranII BinaryFrame Disk Branch CentralJets
open EPI.MovingZero EPI.Incidence.Image
open CategoryTheory.MonoidalCategory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
attribute [local instance] Hartogs.over overClosed BinaryFrame.row_coherent
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
variable {A : MarkedRows v f s} {Q O : Fin 2 → K}
open LineExtension EPI.NativeSymmetricLineSheaf
open EPI.Incidence.Coble.SectionCurve
open EPI.NativeSymmetricLineGlobalFilteredDivision
variable (A) (R : A.C.rows)

abbrev MarkedRows.fastFull (D : Div) (P : Powers) :=
  topLine (conormalBundle A.C.cartier) (A.fastOn D) P.a.toNat

abbrev MarkedRows.intoFull (D : Div) (P : Powers) :
    A.fastH D P →ₗ[K] Γ((A.fastFull D P).obj,⊤) :=
  BinaryFrame.linear K (includeIdeal (A.fastFull D P).obj (A.markAtThree^P.b.toNat))

theorem MarkedRows.intoFull_injective (D : Div) (P : Powers) :
    Function.Injective (A.intoFull D P) := by
  have := Lift.mono_include (A.fastFull D P) (A.markAtThree^P.b.toNat)
  exact fun _ _ h => Lift.mono_section
    (includeIdeal (A.fastFull D P).obj (A.markAtThree^P.b.toNat)) ⊤ h

abbrev MarkedRows.Wzero (D : Div) (P : Powers) (z : ℚ) :=
  BinaryFrame.sections K R.i R.p A.markAtThree
    (order z.den z.num.toNat P.a.toNat P.b.toNat) P.a.toNat (A.fastOn D).obj

abbrev MarkedRows.unrestricted (D : Div) (P : Powers) (z : ℚ) :=
  highest K R.i R.p A.markAtThree (order z.den z.num.toNat P.a.toNat P.b.toNat)
    P.a.toNat (A.fastOn D).obj

theorem MarkedRows.top_jets (x : A.Wzero R D P z) :
    A.unrestricted R D P z x ∈ lineJets (K:=K) (M:=conormalBundle A.C.cartier)
      (j:=R.i) (π:=R.p) (I:=A.markAtThree) (A.fastOn D) P.a.toNat P.b.toNat := by
  have g := highest_mem (M:=conormalBundle A.C.cartier) (L:=A.fastOn D)
    (z:=R.w) K x
  have h : order z.den z.num.toNat P.a.toNat P.b.toNat P.a.toNat = P.b.toNat := by simp [order]
  rw [h] at g
  exact g

/-- Projection to the last quotient with its prescribed zero of order b.
The codomain is literally the space H of Proposition 6.1. -/
def MarkedRows.finalProjection (D : Div) (P : Powers) (z : ℚ) :
    A.Wzero R D P z →ₗ[K] A.fastH D P :=
  let j := jetsEquiv (M:=conormalBundle A.C.cartier) R.short K (A.fastOn D)
    P.a.toNat A.mark_cartier P.b.toNat
  j.symm.toLinearMap.comp ((A.unrestricted R D P z).codRestrict _ (A.top_jets R))

theorem MarkedRows.projection_value (x : A.Wzero R D P z) :
    A.intoFull D P (A.finalProjection R D P z x) = A.unrestricted R D P z x := by
  let j := jetsEquiv (M:=conormalBundle A.C.cartier) R.short K (A.fastOn D)
    P.a.toNat A.mark_cartier P.b.toNat
  exact congrArg Subtype.val (j.apply_symm_apply ⟨_,A.top_jets R x⟩)
end

section
/-! Reduction of arbitrary prescribed subspaces to the critical dimension. -/
variable {k H : Type*} [Field k] [AddCommGroup H] [Module k H] [FiniteDimensional k H]

/-- The test space can always have dimension exactly e. Given any L,
make the test space containing L, or contained in L. -/
theorem adapted_plane (L : Submodule k H) {e : ℤ} (b : 0 ≤ e) (a : e ≤ finrank k H) :
    ∃ U : Submodule k H, (finrank k U:ℤ) = e ∧ (L ≤ U ∨ U ≤ L) := by
  rcases le_total e (finrank k L:ℤ) with i|i
  · obtain ⟨U,h,o,_⟩ := small_subspace L e b
    exact ⟨U,o.trans (min_eq_right i),Or.inr h⟩
  obtain ⟨N,w⟩ := exists_isCompl L
  have t := Submodule.finrank_sup_add_finrank_inf_eq L N
  rw [w.sup_eq_top,w.inf_eq_bot,finrank_top,finrank_bot] at t
  obtain ⟨J,s,d,_⟩ := small_subspace N (e-finrank k L) (by omega)
  have z := Submodule.finrank_sup_add_finrank_inf_eq L J
  rw [(w.disjoint.mono_right s).eq_bot,finrank_bot] at z
  exact ⟨L ⊔ J,by omega,Or.inl le_sup_left⟩

theorem adapted_intersection (L U B : Submodule k H) {e : ℤ}
    (d : (finrank k U:ℤ) = e) (h : L ≤ U ∨ U ≤ L)
    (z : Disjoint U B) (a : (finrank k H:ℤ)-e ≤ finrank k B) :
    IsCompl U B ∧ (finrank k (H ⧸ B):ℤ) = e ∧
      (finrank k (L ⊓ B : Submodule k H):ℤ) = max 0 ((finrank k L:ℤ)-e) := by
  have t := Submodule.finrank_sup_add_finrank_inf_eq U B
  rw [z.eq_bot,finrank_bot] at t
  have m := Submodule.finrank_le (U ⊔ B)
  have g : U ⊔ B = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  have y := B.finrank_quotient_add_finrank
  refine ⟨⟨z,codisjoint_iff.mpr g⟩,by omega,?_⟩
  rcases h with h|h
  · have u := Submodule.finrank_mono h
    rw [(z.mono_left h).eq_bot,finrank_bot]
    omega
  have w : L ⊔ B = ⊤ := top_unique (g ▸ sup_le_sup_right h B)
  have l := Submodule.finrank_sup_add_finrank_inf_eq L B
  rw [w,finrank_top] at l
  omega
end

section
/-! Testing a fixed subspace by one injection on the actual curve. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse
open EPI.ActualNormalConnecting
open Filter Topology BiranII BinaryFrame Disk Branch CentralJets
open EPI.MovingZero EPI.Incidence.Image
open CategoryTheory.MonoidalCategory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
attribute [local instance] Hartogs.over overClosed BinaryFrame.row_coherent
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
variable {A : MarkedRows v f s} {Q O : Fin 2 → K}
open LineExtension EPI.NativeSymmetricLineSheaf
open EPI.Incidence.Coble.SectionCurve
open EPI.NativeSymmetricLineGlobalFilteredDivision
variable (A) (R : A.C.rows)
variable (U : Submodule K (A.fastH D P))

/-- Test the fixed subspace against the quotient before dividing by
the fixed zero at the marked point. -/
def MarkedRows.joined_sections (z : ℚ) :
    (A.Wzero R D P z × U) →ₗ[K] Γ((A.fastFull D P).obj,⊤) :=
  (A.unrestricted R D P z).coprod (-((A.intoFull D P).domRestrict U))

theorem MarkedRows.joined_zero (w : A.Wzero R D P z) (u : U) :
    A.joined_sections R U z (w,u) = 0 ↔ A.finalProjection R D P z w = u.val := by
  let x : Γ((A.fastFull D P).obj,⊤) := A.unrestricted R D P z w
  change x + -(A.intoFull D P u.val) = 0 ↔ _
  have f : x = A.intoFull D P (A.finalProjection R D P z w) := (A.projection_value R w).symm
  rw [← sub_eq_add_neg,sub_eq_zero,f]
  exact (A.intoFull_injective D P).eq_iff

theorem MarkedRows.joined_exact (e : Function.Injective (A.joined_sections R U z)) :
    Function.Injective (A.finalProjection R D P z) ∧
      Disjoint U (LinearMap.range (A.finalProjection R D P z)) := by
  have f := (injective_iff_map_eq_zero _).mp e
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro w h
    exact congrArg Prod.fst (f (w,0) ((A.joined_zero R U w 0).mpr h))
  rw [Submodule.disjoint_def]
  rintro u h ⟨w,rfl⟩
  have d := f (w,⟨_,h⟩) ((A.joined_zero R U w _).mpr rfl)
  exact congrArg (fun v => (v.2:U).val) d

theorem MarkedRows.joined_of_injective
    (h : Function.Injective (A.finalProjection R D P z))
    (d : Disjoint U (LinearMap.range (A.finalProjection R D P z))) :
    Function.Injective (A.joined_sections R U z) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨w,u⟩ k
  have y := (A.joined_zero R U w u).mp k
  have x := Submodule.disjoint_def.mp d u.val u.property ⟨w,y⟩
  exact Prod.ext ((injective_iff_map_eq_zero _).mp h _ (y.trans x)) (Subtype.ext x)
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
