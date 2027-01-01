import EPIPaperICommonFastRankOpenQuotient093

/-! I, §6. One complementary test per prescribed subspace suffices. -/

namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open EPI.Mixed EPI.Elliptic SmoothingWithArcs Cusp FastCurve
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open Finset Module
universe u
variable {D : Div} {P : Powers} {z : ℚ}

section
/-! The universal fixed test restricts to the intrinsic quotient map. -/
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

theorem MarkedRows.joined_iff_avoids :
    Function.Injective (A.joined_sections R U z) ↔
      AvoidsLast A.markAtThree (A.fastOn D)
        (order z.den z.num.toNat P.a.toNat P.b.toNat) P.a.toNat
        (U.map (A.intoFull D P)) R := by
  rw [injective_iff_map_eq_zero]
  constructor
  · rintro f x y ⟨u,h,k⟩
    let w : A.Wzero R D P z := ⟨x,y⟩
    have p : A.finalProjection R D P z w = u :=
      (A.intoFull_injective D P) ((A.projection_value R w).trans k.symm)
    exact congrArg (fun r => r.1.val) (f (w,⟨u,h⟩) ((A.joined_zero R U _ _).mpr p))
  rintro h ⟨w,u⟩ g
  have e := (A.joined_zero R U w u).mp g
  have b : w = 0 := Subtype.ext (h w.val w.property
    ⟨u.val,u.property,(congrArg (A.intoFull D P) e.symm).trans (A.projection_value R w)⟩)
  exact Prod.ext b (Subtype.ext (e.symm.trans (by rw [b,map_zero]; rfl)))
end

section
/-! One extension suffices in the intrinsic test. -/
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
open LineExtension TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.SectionCurve
attribute [local instance] cohomologyBaseModule
attribute [local instance 2100] AffineParameters.zariski
open EPI.NativeSymmetricLineSheaf
variable (A) [Infinite K] (U : Submodule K (A.fastH D P))

theorem MarkedRows.generally_joined
    (c : Crossing.One v 67 f 6 s O) (k : SamePair v f s)
    (ex : ∃ R : A.C.rows, Function.Injective (A.joined_sections R U z)) :
    GeneralRows K (conormalBundle A.C.cartier)
      (fun R => Function.Injective (A.joined_sections R U z)) := by
  let _ := Disk.curve_proper A.C
  let _ := A.integralF
  let _ := A.smoothF
  obtain ⟨p,h⟩ := Lattice.pointed A.meet
  obtain ⟨R,r⟩ := ex
  have a := generally_avoids A.markAtThree (A.fastOn D)
    (order z.den z.num.toNat P.a.toNat P.b.toNat) P.a.toNat
    (U.map (A.intoFull D P)) p h A.genusF (A.fast_line_data c k).2 (mono_order _ _ _ _)
    ⟨R,(A.joined_iff_avoids R U).mp r⟩
  exact a.mono (fun S => (A.joined_iff_avoids S U).mpr)
end

section
/-! Reduction of all the codimension statements to individual examples. -/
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
open LineExtension TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.SectionCurve
attribute [local instance] cohomologyBaseModule
attribute [local instance 2100] AffineParameters.zariski
variable (A) [Infinite K] (L : Submodule K (A.fastH D P))

/-- W₁ need only vanish generically. A single injective joined map,
possibly on a different row, suffices for each test plane. -/
theorem MarkedRows.from_one_extension
    (c : Crossing.One v 67 f 6 s O) (k : SamePair v f s)
    (h : Nonnegative D) (a : 0≤P.a) (b : 0≤P.b) (t : 0<z)
    (s : P.a+3 ≤ pair D fast+9*P.a-P.b) (r : 0≤jetLoss D P z ∧ jetLoss D P z≤P.a)
    (w : GeneralRows K (conormalBundle A.C.cartier) (fun R => A.fastPrevious R D P z = 0))
    (e : ∀ U : Submodule K (A.fastH D P), (finrank K U:ℤ) = jetLoss D P z →
      ∃ R : A.C.rows, Function.Injective (A.joined_sections R U z)) :
    GeneralRows K (conormalBundle A.C.cartier) (fun R => A.transverse R L z) := by
  obtain ⟨U,d,v⟩ := A.adapted L h a b t s r
  exact (w.and (A.generally_joined U c k (e U d))).mono fun R f => v R f.1 f.2
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
