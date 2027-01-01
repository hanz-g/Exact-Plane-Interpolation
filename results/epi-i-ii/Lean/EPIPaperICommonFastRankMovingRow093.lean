import EPIPaperICommonWindowAutomaticHypotheses
import EPIPaperICommonFastRankComplement093
import EPIPaperICommonFastRankOrdinary093

/-! I, §6. Keep the middle bundle fixed and lift the binary test directly on the wedge row. -/

namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open EPI.Mixed EPI.Elliptic SmoothingWithArcs Cusp FastCurve
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open Finset Module
universe u
variable {D : Div} {P : Powers} {z : ℚ}

section
/-! Transport both tests with the three-jet hypothesis only. -/
open CategoryTheory MonoidalCategory AlgebraicGeometry BinaryFrame
open AlgebraicGeometry.Scheme.Modules
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open Branch Filter EPI.MovingZero
open EPIPaperI.ActualInitialWeightIdeals
variable {X : Scheme.{u}} {V : X.Modules} [V.IsQuasicoherent] {U : X.Opens}
  {D₀ M₀ L : InvertibleSheaf X} {j₀ : D₀.obj ⟶ V} {q₀ : V ⟶ M₀.obj}
  {z₀ : j₀ ≫ q₀ = 0} {K : Type u} [Field K] [X.Over (Spec (.of K))]
  {I I₀ : X.IdealSheafData} [IsSeparated (X ↘ Spec (.of K))]
variable (τ : AtTrace (K:=K) I₀ K)
  (b : Pair V U) (l : LineFrame L.obj U)
  (R : PowerSeries K → PowerSeries K → Submodule K (Binary K) → K → Prop)

/-- Transport the two tests along the whole pencil using only the
three-jet bound. No strip or simultaneous-contact hypothesis is needed. -/
theorem motion_pencil [Infinite K] (p : RationalSection K I)
    (s : z.den ≤ 3*z.num.toNat) (a : (ShortComplex.mk _ _ z₀).ShortExact)
    (c : (centre K ≫ τ.g).ker.IsEffectiveCartier) (d : ℕ)
    (t : rankPair K I (withPole c) L j₀ q₀
      (order z.den z.num.toNat P.a.toNat P.b.toNat) P.a.toNat d)
    (e : LineFrame (withPole c).obj U) (h : IsAffineOpen U)
    (hQ : τ.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ U)
    (r : ∀ᶠ y in cofinite, motionAt τ b l I R e j₀ q₀
      (order z.den z.num.toNat P.a.toNat P.b.toNat) P.a.toNat y) :
    nativePencil (L:=L) τ I R c z.num.toNat z.den P.a.toNat P.b.toNat d := by
  obtain ⟨_,M',j',q',z',a',f,_⟩ := r.exists
  refine ⟨V,inferInstance,M',j',q',z',a',?_,?_⟩
  · rw [← weighted_by_direction p L a a' f (mono_order _ _ _ _) (order_step s _ _)]
    exact t.1
  dsimp only
  erw [← order_by_direction p (withPole c ⊗ L) a a' f s]
  refine ⟨t.2,U,h,b,e,l,hQ,?_⟩
  filter_upwards [r] with y u
  obtain ⟨M₁,j₁,q₁,z₁,n,g,O,i,k,B,hO,m,x,γ,w,hx,hγ,f₀⟩ := u
  refine ⟨M₁,j₁,q₁,z₁,n,?_,O,i,k,B,hO,m,x,γ,w,hx,hγ,?_⟩
  · exact (order_by_direction p (withPole c ⊗ L) a n g s _ _ _).symm.le
  rw [← order_by_direction p L a n g s]
  exact f₀
end

section
/-! The fixed-fibre argument directly for the full quotient. -/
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
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineGlobalFilteredDivision
open EPIPaperI.ActualInitialWeightIdeals
open EPI.MovingZero.Binary (liftsKernel initialJets kernel_fixed_fibre unit_preserves_jets)
attribute [local instance] BinaryFrame.openAlgebra
variable {U : Submodule K (A.fastH D P)}
  (i : U →ₗ[K] PowerSeries K) (b : A.PointedFast Q)

/-- Read a possible relation between the two columns of the joined
map on a binary pencil. The point of the pencil selects the row. -/
def MarkedRows.jointRelation (z : ℚ) (γ r : PowerSeries K)
    (S : Submodule K (EPI.MovingZero.Binary K)) (t : K) : Prop :=
  liftsKernel P.a.toNat ((LinearMap.mulLeft K γ).comp i)
    (fun R : A.C.rows => A.joined_sections R U z) r S t

theorem MarkedRows.PointedFast.joined_from_pencil [CharZero K]
    (o : b.pole.x (IsLocalRing.closedPoint K) ∉ A.markAtThree.support) (a : 0 < P.a)
    (j : Function.Injective (initialJets i (finrank K U)))
    (t : nativePencil (L:=A.fastOn D) b.germ A.markAtThree
      (A.jointRelation i z) b.cartier z.num.toNat z.den P.a.toNat P.b.toNat (finrank K U)) :
    ∃ R : A.C.rows, Function.Injective (A.joined_sections R U z) := by
  let _ := Disk.curve_proper A.C
  let _ := A.integralF
  let _ := A.smoothF
  have : QuasiSeparatedSpace A.C.ideal.subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (A.C.ideal.subscheme ↘ Spec (.of K))
  have := A.finite_H D P
  obtain ⟨P₀⟩ := rational_trace A.meet.symm
  obtain ⟨B,v,g,f⟩ := nativePencil.apply b.germ A.markAtThree (A.jointRelation i z)
    P₀ b.over o (by omega) t
  apply kernel_fixed_fibre (fun R : A.C.rows => A.joined_sections R U z) g
  filter_upwards [f] with y u
  obtain ⟨r,γ,S,e,k,m,h,p⟩ := u
  exact ⟨r,S,_,e,m,h,unit_preserves_jets γ k j,p⟩
end

section
/-! Fix the sampled subspace before the local frame of the pencil is known. -/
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
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineGlobalFilteredDivision
open EPIPaperI.ActualInitialWeightIdeals
open EPI.MovingZero.Binary (liftsKernel initialJets kernel_fixed_fibre unit_preserves_jets)
attribute [local instance] BinaryFrame.openAlgebra
variable {U : Submodule K (A.fastH D P)}
  (i : U →ₗ[K] PowerSeries K) (b : A.PointedFast Q)

/-- The sample along a moving point is fixed up to a common unit
which may depend on the frame, but not on the section. -/
def MarkedRows.PointedFast.compatibleRead : Prop :=
  ∀ (W : A.C.ideal.subscheme.Opens) (h : b.atPole W) (a : IsAffineOpen W)
    (e : LineFrame (conormalBundle A.C.cartier).obj W) (l : LineFrame (A.fastOn D).obj W),
    ∃ δ : PowerSeries K, IsUnit δ ∧ ∀ x : U,
      b.germ.read h (topRead a e l (A.intoFull D P x.val)) = δ * i x

theorem MarkedRows.ordinary_sample [CharZero K] [IsAlgClosed K] [Infinite K]
    (U : Submodule K (A.fastH D P)) (pr : Prime f) (p : MarkedMeet.Crossing v f s O)
    {G : (SpecOf K ⟶ A.C.ideal.subscheme) → Prop}
    (o : let _ := A.integralF; onCurveOpen K G) :
    ∃ (Q : Fin 2 → K) (b : A.PointedFast Q), G b.pole.x ∧
      ∃ i : U →ₗ[K] PowerSeries K, b.compatibleRead i ∧
        Function.Injective (initialJets i (finrank K U)) := by
  obtain ⟨Q,b,g,W,h,a,w,l,j⟩ := A.ordinary_top U pr p o
  refine ⟨Q,b,g,b.intrinsicRead U h a w l,?_,j⟩
  intro W' h' a' w' l'
  obtain ⟨δ,k,r⟩ := intrinsic_change b.germ P.a.toNat h h' a a' w l w' l'
  exact ⟨δ,k,fun x => r (A.intoFull D P x.val)⟩
end

section
/-! A fibrewise relation injects into the moving binary model. -/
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
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineGlobalFilteredDivision
open EPIPaperI.ActualInitialWeightIdeals
open EPI.MovingZero.Binary (liftsKernel initialJets kernel_fixed_fibre unit_preserves_jets)
attribute [local instance] BinaryFrame.openAlgebra
variable {U : Submodule K (A.fastH D P)}
  (i : U →ₗ[K] PowerSeries K) (b : A.PointedFast Q)
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
variable (S : A.C.rows) {W : A.C.ideal.subscheme.Opens}
  (hQ : b.atPole W) (h : IsAffineOpen W) (C₀ : Pair S.E W)
  (e : LineFrame (conormalBundle A.C.cartier).obj W)
  (l : LineFrame (A.fastOn D).obj W)
  (ω : (sectionsFunctor W).obj S.E →ₗ[Γ(A.C.ideal.subscheme,W)]
    (sectionsFunctor W).obj S.E →ₗ[Γ(A.C.ideal.subscheme,W)] Γ(A.C.ideal.subscheme,W))
attribute [local instance] row_quasi

set_option maxHeartbeats 1400000 in
/-- Use the moving row itself. On the fixed middle term,
the direction on 3P identifies the weighted spaces exactly. -/
theorem MarkedRows.PointedFast.read_joined_wedge
    (v : z.den ≤ 3*z.num.toNat)
    (δ : PowerSeries K) (y : ∀ x : U,
      b.germ.read hQ (topRead h e l (A.intoFull D P x.val)) = δ * i x)
    (k₀ : IsUnit (ω (C₀ false) (C₀ true))) (u r : Γ(A.C.ideal.subscheme,W)) (t : K)
    (a₀ : b.germ.read hQ u = PowerSeries.X) (alt : ∀ w, ω w w = 0)
    (m : MarkedRows.PointedFast.movesByWedge (A:=A) (D₀:=unitBundle _) C₀ e ω S.i u r t) :
    A.jointRelation i z (b.normalizer hQ C₀ ω P.a.toNat δ k₀) (b.germ.read hQ r)
      (b.polyOnFixedRow (D₀:=unitBundle _) (M₀:=conormalBundle A.C.cartier)
        hQ h C₀ l S.i S.p P z) t := by
  let _ := Disk.curve_proper A.C
  let _ := A.integralF
  have : QuasiSeparatedSpace A.C.ideal.subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (A.C.ideal.subscheme ↘ Spec (.of K))
  obtain ⟨P₀⟩ := rational_trace A.meet.symm
  obtain ⟨j,π,k,n,p,q⟩ := m
  let R : A.C.rows := ⟨S.E,j,π,k,n⟩
  refine ⟨R,?_⟩
  intro w x a
  have m₀ : w.val ∈ A.Wzero S D P z := by
    exact (order_by_direction (D:=unitBundle _) (D':=unitBundle _)
      (M:=conormalBundle A.C.cartier) (M':=conormalBundle A.C.cartier)
      P₀ (A.fastOn D) S.short n p v P.a.toNat P.b.toNat P.a.toNat).symm.le w.property
  have u₀ : (project π P.a.toNat (A.fastOn D).obj).app ⊤ w.val = A.intoFull D P x.val :=
    (A.projection_value R w).symm.trans
      (congrArg (A.intoFull D P) ((A.joined_zero R U w x).mp a))
  let F := actualNativeFormalBinary b.germ hQ h C₀ l P.a.toNat
  refine ⟨⟨F w.val,w.val,m₀,rfl⟩,?_,?_⟩
  · change EPI.MovingZero.Binary.read _ _ _ (F w.val) =
      b.normalizer hQ C₀ ω P.a.toNat δ k₀ * i x
    have g := native_wedge b.germ hQ h C₀ l ω alt π e u r t a₀ q w.val
    apply ((k₀.map (b.germ.read hQ)).pow P.a.toNat).mul_left_cancel
    rw [← mul_assoc,b.normalizer_eq,← y,← u₀]
    exact g.symm
  intro f
  apply Subtype.ext
  apply native_injective (D:=unitBundle _) (M:=conormalBundle A.C.cartier)
    b.germ hQ h C₀ l S.short P.a.toNat
  exact (congrArg Subtype.val f).trans (map_zero F).symm
end

section
/-! Pass the two moving directions to the intrinsic binary pencil. -/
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
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineGlobalFilteredDivision
open EPIPaperI.ActualInitialWeightIdeals
open EPI.MovingZero.Binary (liftsKernel initialJets kernel_fixed_fibre unit_preserves_jets)
attribute [local instance] BinaryFrame.openAlgebra
variable {U : Submodule K (A.fastH D P)}
  (i : U →ₗ[K] PowerSeries K) (b : A.PointedFast Q)
variable (S : A.C.rows) {W : A.C.ideal.subscheme.Opens}
attribute [local instance] row_quasi

theorem MarkedRows.PointedFast.pencil_for_sample [Infinite K]
    (c : b.compatibleRead i) (v : z.den ≤ 3*z.num.toNat)
    (r : b.pureRanks S D P z (finrank K U))
    (h : b.atPole W) (a : IsAffineOpen W)
    (B : Pair S.E W) (p : LineFrame (withPole b.cartier).obj W)
    (l : LineFrame (A.fastOn D).obj W)
    (u : b.twoMotions (D₀:=unitBundle _) B p S.i) :
    nativePencil (L:=A.fastOn D) b.germ A.markAtThree
      (A.jointRelation i z) b.cartier z.num.toNat z.den P.a.toNat P.b.toNat (finrank K U) := by
  let _ := Disk.curve_proper A.C
  obtain ⟨P₀⟩ := rational_trace A.meet.symm
  refine motion_pencil (L:=A.fastOn D) (D₀:=unitBundle _) (M₀:=conormalBundle A.C.cartier)
    b.germ B l (A.jointRelation i z) P₀ v S.short b.cartier _ r p a h ?_
  filter_upwards [u] with y j
  obtain ⟨M₁,j₁,q₁,z₁,n,v₀,O,f,g,k,C,e,x,w,ω,f₀,a₀,a₁,a₂,a₃,a₄,a₅⟩ := j
  obtain ⟨δ,nδ,mδ⟩ := c O k g e (l.restrict f)
  refine ⟨M₁,j₁,q₁,z₁,n,v₀,O,f,g,C,k,f₀,w,_,a₁,a₂,
    b.normalizer_unit k C ω P.a.toNat nδ a₄,?_⟩
  filter_upwards [a₅] with t zt
  exact b.read_joined_wedge i S k g C e (l.restrict f) ω v δ mδ a₄ x w t a₀ a₃ zt
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
