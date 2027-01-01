import EPIPaperICommonWindowAutomaticHypotheses
import EPIPaperICommonFastRankNumerators093
import EPIPaperICommonFastRankComplement093

/-! I, §6. Ordinary jets of an arbitrary fixed subspace of the complete intrinsic quotient. -/

namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open EPI.Mixed EPI.Elliptic SmoothingWithArcs Cusp FastCurve
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open Finset Module
universe u
variable {D : Div} {P : Powers} {z : ℚ}

section
/-! Meet a geometric open and an ordinary jet condition at once. -/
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
open TopologicalSpace Lift IsLocalRing
open EPI.Incidence.Coble.SectionCurve
variable {X Y : Scheme.{u}} {U : X.Opens} {V : Y.Opens}
open EPI.NativeSymmetricLineSheaf TauCeti.AlgebraicGeometry.Scheme.Modules
attribute [local instance] openAlgebra globalSectionsBaseModule
variable {W : A.C.ideal.subscheme.Opens} {F : Type u} [AddCommGroup F] [Module K F]
  [FiniteDimensional K F]
open EPI.Elliptic.Binary EPI.MovingZero.Binary
open EPI.Incidence.Coble.ProjCoordinates
open MvPolynomial hiding X C constantCoeff
variable [CharZero K] [IsAlgClosed K] [Infinite K]
variable (A)

/-- An ordinary pole for any finite-dimensional subspace of the
coordinate ring, meeting an independently prescribed dense open. -/
theorem MarkedRows.pole_for_space (j : F →ₗ[K] Coord f) (i : Function.Injective j)
    (pr : Prime f) (p : MarkedMeet.Crossing v f s O)
    {G : (SpecOf K ⟶ A.C.ideal.subscheme) → Prop}
    (o : let _ := A.integralF; onCurveOpen K G) :
    ∃ Q : Fin 2 → K, (∀ l, Q ≠ markCoordinate (v l)) ∧
      ∃ b : A.PointedFast Q, G b.pole.x ∧
        Function.Injective (initialJets (b.ρ.toLinearMap.comp j) (finrank K F)) := by
  obtain ⟨T,x⟩ := A.pole_values o
  obtain ⟨g,t,h⟩ := ordinary_embedding j i pr p
  obtain ⟨Q,u,w,a,_,z⟩ := EPI.MovingZero.avoids pr p T t
  obtain ⟨ρ,m,k,c,l⟩ := h Q a u w
  let _ := A.integralF
  obtain ⟨r,d,y,e,q⟩ := actual_original_ordinary_formal_curve_point A.i a m k A.X A.curveF
  let b : A.PointedFast Q := ⟨ρ,m,k,c,⟨r,e,y,bot_le⟩,d,q⟩
  exact ⟨Q,a,b,x b z,l⟩
end

section
/-! Separate any finite-dimensional family of local functions at an ordinary pole. -/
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
open TopologicalSpace Lift IsLocalRing
open EPI.Incidence.Coble.SectionCurve
variable {X Y : Scheme.{u}} {U : X.Opens} {V : Y.Opens}
open EPI.NativeSymmetricLineSheaf TauCeti.AlgebraicGeometry.Scheme.Modules
attribute [local instance] openAlgebra globalSectionsBaseModule
variable {W : A.C.ideal.subscheme.Opens} {F : Type u} [AddCommGroup F] [Module K F]
  [FiniteDimensional K F]
open EPI.Elliptic.Binary EPI.MovingZero.Binary
open EPI.Incidence.Coble.ProjCoordinates
open MvPolynomial hiding X C constantCoeff
variable [CharZero K] [IsAlgClosed K] [Infinite K]

/-- It is enough to separate the numerators: no auxiliary
nonvanishing condition on the common denominator at Q is needed. -/
theorem MarkedRows.PointedFast.ordinary_in_open (b : A.PointedFast Q) (hQ : b.atPole W)
    (k : W ≤ A.C.ideal.subschemeι ⁻¹ᵁ ordinaryChart v)
    (r : F →ₗ[K] Γ(A.C.ideal.subscheme,W)) (e : Function.Injective r)
    (pr : Prime f) (p : MarkedMeet.Crossing v f s O)
    {G : (SpecOf K ⟶ A.C.ideal.subscheme) → Prop}
    (o : let _ := A.integralF; onCurveOpen K G) :
    ∃ (Q' : Fin 2 → K) (b' : A.PointedFast Q'), G b'.pole.x ∧
      ∃ h : b'.atPole W, Function.Injective
        (initialJets ((b'.germ.taylor h).toLinearMap.comp r) (finrank K F)) := by
  let _ := A.integralF
  obtain ⟨q,j,u,a⟩ := b.numerators hQ k r e
  have w : onCurveOpen K (fun t : SpecOf K ⟶ A.C.ideal.subscheme => t (closedPoint K) ∈ W) :=
    ⟨W,BinaryFrame.contains W ⟨⟨_,hQ⟩⟩,fun _ _ y => y⟩
  obtain ⟨Q',_,b',⟨l,n⟩,x⟩ := A.pole_for_space j u pr p (o.and w)
  change b'.germ.g (centre K (closedPoint K)) ∈ W at n
  rw [centre_image] at n
  refine ⟨Q',b',l,n,(injective_iff_map_eq_zero _).mpr ?_⟩
  intro t h
  have m : PowerSeries.X ^ finrank K F ∣ b'.germ.read n (r t) := (initialJets_zero _).mp h
  have d : PowerSeries.X ^ finrank K F ∣ b'.ρ (j t) := by
    rw [a _ b' n]
    exact dvd_mul_of_dvd_right m _
  exact x (((initialJets_zero t).mpr d).trans (map_zero _).symm)
end

section
/-! Obtain an ordinary Taylor basis in the complete last quotient. -/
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
open TopologicalSpace Lift IsLocalRing
open EPI.Incidence.Coble.SectionCurve
variable {X Y : Scheme.{u}} {U : X.Opens} {V : Y.Opens}
open EPI.NativeSymmetricLineSheaf TauCeti.AlgebraicGeometry.Scheme.Modules
attribute [local instance] openAlgebra globalSectionsBaseModule
variable {W : A.C.ideal.subscheme.Opens} {F : Type u} [AddCommGroup F] [Module K F]
  [FiniteDimensional K F]
open EPI.Elliptic.Binary EPI.MovingZero.Binary
open EPI.Incidence.Coble.ProjCoordinates
open MvPolynomial hiding X C constantCoeff
variable [CharZero K] [IsAlgClosed K] [Infinite K]
variable (U : Submodule K (A.fastH D P))

abbrev MarkedRows.chartRead (a : IsAffineOpen W)
    (w : LineFrame (conormalBundle A.C.cartier).obj W) (l : LineFrame (A.fastOn D).obj W) :
    U →ₗ[K] Γ(A.C.ideal.subscheme,W) :=
  (readTop K w a l P.a.toNat).comp ((A.intoFull D P).domRestrict U)

abbrev MarkedRows.PointedFast.intrinsicRead (b : A.PointedFast Q) (h : b.atPole W)
    (a : IsAffineOpen W) (w : LineFrame (conormalBundle A.C.cartier).obj W)
    (l : LineFrame (A.fastOn D).obj W) : U →ₗ[K] PowerSeries K :=
  (b.germ.taylor h).toLinearMap.comp (A.chartRead U a w l)

set_option maxHeartbeats 1600000 in
/-- Ordinary jets of an arbitrary subspace of the full last quotient,
at a point satisfying any given open condition on the curve. -/
theorem MarkedRows.ordinary_top (pr : Prime f) (p : MarkedMeet.Crossing v f s O)
    {G : (SpecOf K ⟶ A.C.ideal.subscheme) → Prop}
    (o : let _ := A.integralF; onCurveOpen K G) :
    ∃ (Q : Fin 2 → K) (b : A.PointedFast Q), G b.pole.x ∧
      ∃ (W : A.C.ideal.subscheme.Opens) (h : b.atPole W) (a : IsAffineOpen W)
        (w : LineFrame (conormalBundle A.C.cartier).obj W) (l : LineFrame (A.fastOn D).obj W),
        Function.Injective (initialJets (b.intrinsicRead U h a w l) (finrank K U)) := by
  let _ := A.integralF
  let _ := Disk.curve_proper A.C
  let _ := A.smoothF
  let _ := coord_domain pr
  have := A.finite_H D P
  obtain ⟨Q,n,b,_,_⟩ := A.pole_for_space (Algebra.linearMap K (Coord f))
    (algebraMap K (Coord f)).injective pr p o
  obtain ⟨W,h,a,k⟩ := b.ordinary_affine n
  let l : LineFrame (A.fastOn D).obj W := ordinaryOnCurve inf_le_left inf_le_right A.i A.C D k
  let w : LineFrame (conormalBundle A.C.cartier).obj W := conormalFrame A.C (ordinaryOnCurve inf_le_left inf_le_right A.i A.C fast k)
  have r : Function.Injective (A.chartRead U a w l) :=
    (readTop_injective K w a l P.a.toNat ⟨⟨_,h⟩⟩).comp
      ((A.intoFull_injective D P).comp U.subtype_injective)
  obtain ⟨Q',b',d,c,j⟩ := b.ordinary_in_open h k (A.chartRead U a w l) r pr p o
  exact ⟨Q',b',d,W,c,a,w,l,j⟩
end

section
/-! Compare unrestricted top sections by projecting out of the split bundle. -/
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
open TopologicalSpace Lift IsLocalRing
open EPI.Incidence.Coble.SectionCurve
variable {X Y : Scheme.{u}} {U : X.Opens} {V : Y.Opens}
open EPI.NativeSymmetricLineSheaf TauCeti.AlgebraicGeometry.Scheme.Modules
attribute [local instance] openAlgebra globalSectionsBaseModule
variable [X.Over (Spec (.of K))] {M L : InvertibleSheaf X} {I : X.IdealSheafData}
  {W : X.Opens}
attribute [local instance] row_quasi

/-- The comparison for a projected section also compares every
section of the quotient line: use the split row. -/
theorem intrinsic_change (τ : AtTrace (K:=K) I K) (m : ℕ)
    (hQ : τ.g (closedPoint (PowerSeries K)) ∈ U)
    (hO : τ.g (closedPoint (PowerSeries K)) ∈ W)
    (h : IsAffineOpen U) (g : IsAffineOpen W)
    (e : LineFrame M.obj U) (l : LineFrame L.obj U)
    (e' : LineFrame M.obj W) (l' : LineFrame L.obj W) :
    ∃ d : PowerSeries K, IsUnit d ∧ ∀ s : Γ(symPow M.obj m ⊗ L.obj,⊤),
      τ.read hO (topRead g e' l' s) = d * τ.read hQ (topRead h e l s) := by
  obtain ⟨d,u,f⟩ := common_pole_unit τ m hQ hO h g e l e' l'
  refine ⟨d,u,fun s => ?_⟩
  let R : LineExtension.Rows M := Presented.ambient (𝟙_ X.Modules) M.obj
  let j : M.obj ⟶ R.E := biprod.inr
  have k : j ≫ R.p = 𝟙 M.obj := biprod.inr_snd
  have t : (project R.p m L.obj).app ⊤ ((project j m L.obj).app ⊤ s) = s := by
    change (project j m L.obj ≫ project R.p m L.obj).app ⊤ s = s
    rw [project_comp,k,project_id]
    rfl
  have a := f R.E R.i R.p R.w R.short ((project j m L.obj).app ⊤ s)
  rwa [t] at a
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
