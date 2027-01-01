import EPIPaperICommonSymmetricMovingTop
import EPIPaperICommonGermPencilToSectionNine

/-! I §6. Motion in the actual conormal class, with an invariant pole normalization -/

/-! I §6. An intrinsic top section, evaluated at the same actual pole for all extension classes -/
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
variable (A : MarkedRows v f s)

open EPI.Elliptic.Binary EPI.MovingZero
open FastCurve Smoothing Seam MarkedSlice IntegralSpecialization
open EPI.Incidence.Image


attribute [local instance] openAlgebra
variable {T : Div} {q p a c : ℕ}

open scoped Polynomial
open EPI.MovingZero.Binary (liftsKernel initialJets kernel_readout)
variable (U : Submodule K (OnFast A.C (EPI.Mixed.residual D P)))

open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble (restrictTo)
open MvPolynomial hiding X C constantCoeff
open EPI.Incidence.Coble.BlowBase (coordsOf)
open EPI.Incidence.Coble.ProjCoordinates
variable (N : A.G.rows)
variable {O : Fin 2 → K}

variable {A}
variable {Q : Fin 2 → K} (b : A.PointedFast Q)

open TauCeti.AlgebraicGeometry (InvertibleSheaf)

open CategoryTheory.MonoidalCategory AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct
variable {O₀ : A.C.ideal.subscheme.Opens}
open EPI.NativeSymmetricLineSheaf
open EPIPaperI.ActualInitialWeightIdeals


abbrev MarkedRows.fastOn (A : MarkedRows v f s) (D : Div) := onCurve A.C (markedLine (separate A.i) D)

abbrev MarkedRows.PointedFast.atPole (O : A.C.ideal.subscheme.Opens) : Prop :=
  b.germ.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ O

abbrev MarkedRows.PointedFast.fastTopAt (hQ : b.atPole O₀) (h : IsAffineOpen O₀)
    (e : LineFrame (conormalBundle A.C.cartier).obj O₀)
    (l : LineFrame (A.fastOn D).obj O₀) (x : A.C.group) (w : A.fastW x D P z) :=
  b.germ.read hQ (topRead h e l
    ((BinaryFrame.project (A.fastChart x D P).model.p P.a.toNat (A.fastOn D).obj).app ⊤ w.val))

def MarkedRows.PointedFast.agreesAtPole (D : Div) (P : Powers) (z : ℚ)
    (hQ : b.atPole O₀) (h : IsAffineOpen O₀)
    (e : LineFrame (conormalBundle A.C.cartier).obj O₀)
    (l : LineFrame (A.fastOn D).obj O₀) (δ : PowerSeries K) : Prop :=
  ∀ (x : A.C.group) (w : A.fastW x D P z) (a : Coord f),
    lastRead A.C (A.fastChart x D P).chart z.den z.num.toNat P.a.toNat P.b.toNat w =
      (A.fastChart x D P).chart.φ a →
    b.fastTopAt hQ h e l x w = δ * b.ρ a

abbrev MarkedRows.markAtThree (A : MarkedRows v f s) := traceIdeal A.C A.G.ideal

abbrev MarkedRows.movedClass (A : MarkedRows v f s) {V : A.C.ideal.subscheme.Modules}
    {j : 𝟙_ A.C.ideal.subscheme.Modules ⟶ V}
    {q : V ⟶ (conormalBundle A.C.cartier).obj} {k : j ≫ q = 0}
    (u : (ShortComplex.mk _ _ k).ShortExact) :=
  A.C.cls ⟨V,j,q,k,u⟩

theorem MarkedRows.movedRow {V : A.C.ideal.subscheme.Modules}
    {j : 𝟙_ A.C.ideal.subscheme.Modules ⟶ V}
    {q : V ⟶ (conormalBundle A.C.cartier).obj} {k : j ≫ q = 0}
    (u : (ShortComplex.mk _ _ k).ShortExact) (D : Div) (P : Powers) :
    let R := (A.fastChart (A.movedClass u) D P).model
    ∃ g : R.E ≅ V, R.i ≫ g.hom = j ∧ g.hom ≫ q = R.p := by
  let R := (A.fastChart (A.movedClass u) D P).model
  have a : A.C.cls R = A.movedClass u := A.F.matchesClass _ _ _
  exact ((classify_conormal A.C.cartier).2.1 R ⟨V,j,q,k,u⟩).mpr a

end
end EPI.Incidence.Coble.TwoWeights.Applications

/-! The common unit may be fixed only up to a nonzero scalar on each relation -/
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
variable {A : MarkedRows v f s}

open EPI.Elliptic.Binary EPI.MovingZero
open FastCurve Smoothing Seam MarkedSlice IntegralSpecialization
open EPI.Incidence.Image


attribute [local instance] openAlgebra
variable {T : Div} {q p a c : ℕ}

open scoped Polynomial
open EPI.MovingZero.Binary (liftsKernel initialJets kernel_readout)
variable (U : Submodule K (OnFast A.C (EPI.Mixed.residual D P)))

open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble (restrictTo)
open MvPolynomial hiding X C constantCoeff
open EPI.Incidence.Coble.BlowBase (coordsOf)
open EPI.Incidence.Coble.ProjCoordinates
variable (N : A.G.rows)
variable {O : Fin 2 → K}

variable {Q : Fin 2 → K} (b : A.PointedFast Q)

open TauCeti.AlgebraicGeometry (InvertibleSheaf)

open CategoryTheory.MonoidalCategory AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct
variable {O₀ : A.C.ideal.subscheme.Opens}
open EPI.NativeSymmetricLineSheaf
open EPIPaperI.ActualInitialWeightIdeals

variable {V : A.C.ideal.subscheme.Modules} [V.IsQuasicoherent]
  {D₀ M₀ : InvertibleSheaf A.C.ideal.subscheme} {j₀ : D₀.obj ⟶ V} {q₀ : V ⟶ M₀.obj}
  {z₀ : j₀ ≫ q₀ = 0}
variable {j : 𝟙_ A.C.ideal.subscheme.Modules ⟶ V}
    {π : V ⟶ (conormalBundle A.C.cartier).obj} {k : j ≫ π = 0}
  (hQ : b.atPole O₀) (h : IsAffineOpen O₀)
  (C₀ : Pair V O₀) (e : LineFrame (conormalBundle A.C.cartier).obj O₀)
  (l : LineFrame (A.fastOn D).obj O₀)
  (ω : (sectionsFunctor O₀).obj V →ₗ[Γ(A.C.ideal.subscheme,O₀)]
    (sectionsFunctor O₀).obj V →ₗ[Γ(A.C.ideal.subscheme,O₀)] Γ(A.C.ideal.subscheme,O₀))


abbrev MarkedRows.PointedFast.polyOnFixedRow
    (j₀ : D₀.obj ⟶ V) (q₀ : V ⟶ M₀.obj) (P : Powers) (z : ℚ) :=
  (actualSaturatedWeightedSections (K:=K) j₀ q₀ A.markAtThree
    (order z.den z.num.toNat P.a.toNat P.b.toNat) P.a.toNat (A.fastOn D).obj).map
      (actualNativeFormalBinary b.germ hQ h C₀ l P.a.toNat)

theorem MarkedRows.PointedFast.wedgeRead
    (t₀ : Contact P z) (d : (ShortComplex.mk _ _ z₀).ShortExact)
    (n : (ShortComplex.mk _ _ k).ShortExact)
    (p : (Scheme.Modules.pullback (A.markAtThree^3).subschemeι).map (j₀ ≫ π) = 0)
    (u r : Γ(A.C.ideal.subscheme,O₀)) (t : K)
    (a₀ : b.germ.read hQ u = PowerSeries.X)
    (alt : ∀ w, ω w w = 0)
    (w : ∀ v, e.synthesis.symm (π.app O₀ v) =
      ω v (movingVector C₀ u r (algebraMap K Γ(A.C.ideal.subscheme,O₀) t)))
    (s₀ : A.fastW (A.movedClass n) D P z) :
    ∃ F : b.polyOnFixedRow hQ h C₀ l j₀ q₀ P z,
      b.fastTopAt hQ h e l (A.movedClass n) s₀ =
        (b.germ.read hQ (ω (C₀ false) (C₀ true))) ^ P.a.toNat *
          EPI.MovingZero.Binary.read (b.germ.read hQ r) P.a.toNat t F.val ∧
      (F = 0 → s₀ = 0) := by
  let _ := Disk.curve_proper A.C
  let _ := A.integralF
  have : QuasiSeparatedSpace A.C.ideal.subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (A.C.ideal.subscheme ↘ Spec (.of K))
  obtain ⟨P₀⟩ := rational_trace A.meet.symm
  obtain ⟨g,i,q⟩ := A.movedRow n D P
  let R := (A.fastChart (A.movedClass n) D P).model
  obtain ⟨F,y,hf⟩ := read_motion (D:=𝟙_ (InvertibleSheaf A.C.ideal.subscheme))
    (M:=conormalBundle A.C.cartier) (L:=A.fastOn D)
    b.germ hQ h C₀ l ω P₀ t₀ d n R.short g i q p e u r t a₀ alt w s₀.val s₀.property
  exact ⟨F,y,fun h => Subtype.ext (hf h)⟩

def MarkedRows.PointedFast.normalizer (a : ℕ) (δ : PowerSeries K)
    (k₀ : IsUnit (ω (C₀ false) (C₀ true))) : PowerSeries K :=
  (↑((k₀.map (b.germ.read hQ)).unit⁻¹) : PowerSeries K)^a * δ

omit [V.IsQuasicoherent] in
theorem MarkedRows.PointedFast.normalizer_eq (a : ℕ) (δ : PowerSeries K)
    (k₀ : IsUnit (ω (C₀ false) (C₀ true))) :
    b.germ.read hQ (ω (C₀ false) (C₀ true)) ^ a * b.normalizer hQ C₀ ω a δ k₀ = δ := by
  unfold normalizer
  rw [← mul_assoc,← mul_pow]
  simp

omit [V.IsQuasicoherent] in
theorem MarkedRows.PointedFast.normalizer_unit (a : ℕ) {δ : PowerSeries K} (d : IsUnit δ)
    (k₀ : IsUnit (ω (C₀ false) (C₀ true))) : IsUnit (b.normalizer hQ C₀ ω a δ k₀) :=
  (((k₀.map (b.germ.read hQ)).unit⁻¹).isUnit.pow a).mul d

theorem MarkedRows.PointedFast.reads_wedge (δ : PowerSeries K)
    (y : b.agreesAtPole D P z hQ h e l δ) (k₀ : IsUnit (ω (C₀ false) (C₀ true)))
    (t₀ : Contact P z) (d : (ShortComplex.mk _ _ z₀).ShortExact)
    (n : (ShortComplex.mk _ _ k).ShortExact)
    (p : (Scheme.Modules.pullback (A.markAtThree^3).subschemeι).map (j₀ ≫ π) = 0)
    (u r : Γ(A.C.ideal.subscheme,O₀)) (t : K)
    (a₀ : b.germ.read hQ u = PowerSeries.X)
    (alt : ∀ w, ω w w = 0)
    (w : ∀ v, e.synthesis.symm (π.app O₀ v) =
      ω v (movingVector C₀ u r (algebraMap K Γ(A.C.ideal.subscheme,O₀) t))) :
    b.readsPlane D P z (b.normalizer hQ C₀ ω P.a.toNat δ k₀)
      (b.germ.read hQ r) (b.polyOnFixedRow hQ h C₀ l j₀ q₀ P z) t := by
  refine ⟨A.movedClass n,?_⟩
  intro v a eq
  obtain ⟨F,g,zF⟩ := b.wedgeRead hQ h C₀ e l ω t₀ d n p u r t a₀ alt w v
  refine ⟨F,?_,zF⟩
  apply ((k₀.map (b.germ.read hQ)).pow P.a.toNat).mul_left_cancel
  rw [← g,← mul_assoc,b.normalizer_eq,y _ _ _ eq]

def MarkedRows.PointedFast.projectiveTop (D : Div) (P : Powers) (z : ℚ)
    (hQ : b.atPole O₀) (h : IsAffineOpen O₀)
    (e : LineFrame (conormalBundle A.C.cartier).obj O₀)
    (l : LineFrame (A.fastOn D).obj O₀) (δ : PowerSeries K) : Prop :=
  ∀ (x : A.C.group) (w : A.fastW x D P z) (a : Coord f),
    lastRead A.C (A.fastChart x D P).chart z.den z.num.toNat P.a.toNat P.b.toNat w =
      (A.fastChart x D P).chart.φ a →
    ∃ c : K, c ≠ 0 ∧ c • b.fastTopAt hQ h e l x w = δ * b.ρ a


theorem MarkedRows.PointedFast.agreesAtPole.projective {δ : PowerSeries K}
    (t : b.agreesAtPole D P z hQ h e l δ) : b.projectiveTop D P z hQ h e l δ :=
  fun x w a r => ⟨1,one_ne_zero,(one_smul K _).trans (t x w a r)⟩

theorem MarkedRows.PointedFast.reads_wedge_up_to_scalar (δ : PowerSeries K)
    (y : b.projectiveTop D P z hQ h e l δ) (k₀ : IsUnit (ω (C₀ false) (C₀ true)))
    (t₀ : Contact P z) (d : (ShortComplex.mk _ _ z₀).ShortExact)
    (n : (ShortComplex.mk _ _ k).ShortExact)
    (p : (Scheme.Modules.pullback (A.markAtThree^3).subschemeι).map (j₀ ≫ π) = 0)
    (u r : Γ(A.C.ideal.subscheme,O₀)) (t : K)
    (a₀ : b.germ.read hQ u = PowerSeries.X)
    (alt : ∀ w, ω w w = 0)
    (w : ∀ v, e.synthesis.symm (π.app O₀ v) =
      ω v (movingVector C₀ u r (algebraMap K Γ(A.C.ideal.subscheme,O₀) t))) :
    b.readsPlane D P z (b.normalizer hQ C₀ ω P.a.toNat δ k₀)
      (b.germ.read hQ r) (b.polyOnFixedRow hQ h C₀ l j₀ q₀ P z) t := by
  refine ⟨A.movedClass n,?_⟩
  intro v a eq
  obtain ⟨F,g,zF⟩ := b.wedgeRead hQ h C₀ e l ω t₀ d n p u r t a₀ alt w v
  obtain ⟨r₀,nr,y₀⟩ := y _ _ _ eq
  refine ⟨r₀ • F,?_,fun p => zF ((smul_eq_zero.mp p).resolve_left nr)⟩
  apply ((k₀.map (b.germ.read hQ)).pow P.a.toNat).mul_left_cancel
  rw [Submodule.coe_smul_of_tower,_root_.map_smul,mul_smul_comm,← g,y₀,← mul_assoc,b.normalizer_eq]

variable {O₁ : A.C.ideal.subscheme.Opens}
  (B : Pair V O₁) (p : LineFrame (withPole b.cartier).obj O₁)
  (L : LineFrame (A.fastOn D).obj O₁)


def MarkedRows.PointedFast.movesByWedge (j₀ : D₀.obj ⟶ V)
    (u r : Γ(A.C.ideal.subscheme,O₀)) (t : K) : Prop :=
  ∃ (j : 𝟙_ A.C.ideal.subscheme.Modules ⟶ V)
      (π : V ⟶ (conormalBundle A.C.cartier).obj) (k : j ≫ π = 0),
    (ShortComplex.mk _ _ k).ShortExact ∧
    (Scheme.Modules.pullback (A.markAtThree^3).subschemeι).map (j₀ ≫ π) = 0 ∧
    ∀ v, e.synthesis.symm (π.app O₀ v) =
      ω v (movingVector C₀ u r (algebraMap K Γ(A.C.ideal.subscheme,O₀) t))

theorem MarkedRows.PointedFast.wedge_motionAt
    (t₀ : Contact P z) (d : (ShortComplex.mk _ _ z₀).ShortExact)
    {M₁ : InvertibleSheaf A.C.ideal.subscheme} {j₁ : (withPole b.cartier).obj ⟶ V}
    {q₁ : V ⟶ M₁.obj} {z₁ : j₁ ≫ q₁ = 0} (n : (ShortComplex.mk _ _ z₁).ShortExact)
    (p₀ : (Scheme.Modules.pullback (A.markAtThree^3).subschemeι).map (j₀ ≫ q₁) = 0)
    (i : O₀ ⟶ O₁) (f : SameAtPole b.germ B hQ C₀ i)
    (u r : Γ(A.C.ideal.subscheme,O₀)) (y : K)
    (a₀ : b.germ.read hQ u = PowerSeries.X)
    (v : PowerSeries.constantCoeff (b.germ.read hQ r) = y)
    (g : j₁.app O₀ (p.restrict i).section₀ = C₀ true - r • C₀ false)
    (alt : ∀ w, ω w w = 0) (k₀ : IsUnit (ω (C₀ false) (C₀ true)))
    (δ : PowerSeries K) (unit : IsUnit δ)
    (x : b.projectiveTop D P z hQ h e (L.restrict i) δ)
    (w : ∀ᶠ t in cofinite, MarkedRows.PointedFast.movesByWedge (A:=A) C₀ e ω j₀ u r t) :
    motionAt b.germ B L A.markAtThree (b.readsPlane D P z) p j₀ q₀
      (order z.den z.num.toNat P.a.toNat P.b.toNat) P.a.toNat y := by
  refine ⟨M₁,j₁,q₁,z₁,n,p₀,O₀,i,h,C₀,hQ,f,r,_,v,g,
    b.normalizer_unit hQ C₀ ω P.a.toNat unit k₀,?_⟩
  filter_upwards [w] with t zt
  obtain ⟨j,π,k,t₁,a,b'⟩ := zt
  exact b.reads_wedge_up_to_scalar hQ h C₀ e (L.restrict i) ω δ x k₀ t₀ d t₁ a u r t a₀ alt b'

end
end EPI.Incidence.Coble.TwoWeights.Applications
