import EPIPaperICommonApplicationPoleOverlap

/-! Fixed normalization and two geometric motions at one pole -/

/-! One change of pole chart gives a common unit for all extensions, sections and motions -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {D M L : InvertibleSheaf X} {j : D.obj ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)

open Branch
variable {K : Type u} [Field K] [X.Over (Spec (.of K))] {I₀ : X.IdealSheafData}
attribute [local instance] openAlgebra


theorem LineFrame.change_unit (e e' : LineFrame T U) :
    ∃ a : Γ(X,U), IsUnit a ∧ e.section₀ = a • e'.section₀ := by
  obtain ⟨a,r⟩ := e'.at_self.2 e.section₀
  obtain ⟨v,s⟩ := e.at_self.2 e'.section₀
  refine ⟨a,IsUnit.of_mul_eq_one v (e.at_self.1 ?_),r.symm⟩
  change (a * v) • e.section₀ = (1 : Γ(X,U)) • e.section₀
  dsimp only at r s
  rw [mul_smul,s,r,one_smul]

theorem common_pole_unit (τ : AtTrace (K:=K) I₀ K) (m : ℕ)
    (hQ : τ.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ U)
    (hO : τ.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ O)
    (h : IsAffineOpen U) (g : IsAffineOpen O)
    (e : LineFrame M.obj U) (l : LineFrame L.obj U)
    (e' : LineFrame M.obj O) (l' : LineFrame L.obj O) :
    ∃ d : PowerSeries K, IsUnit d ∧
    ∀ (V : X.Modules) [V.IsQuasicoherent] (j : 𝟙_ X.Modules ⟶ V) (q : V ⟶ M.obj)
      (z : j ≫ q = 0), (ShortComplex.mk _ _ z).ShortExact →
    ∀ s : Γ(symPow V m ⊗ L.obj,⊤),
      τ.read hO (topRead g e' l' ((project q m L.obj).app ⊤ s)) =
        d * τ.read hQ (topRead h e l ((project q m L.obj).app ⊤ s)) := by
  obtain ⟨R,f,r,k⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show τ.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ U ⊓ O from ⟨hQ,hO⟩)
  have a : IsAffineOpen R := f
  let i : R ⟶ U := homOfLE (k.trans inf_le_left)
  let j : R ⟶ O := homOfLE (k.trans inf_le_right)
  obtain ⟨x,hx,u⟩ := (e.restrict i).change_unit (e'.restrict j)
  obtain ⟨y,hy,v⟩ := (l.restrict i).change_unit (l'.restrict j)
  refine ⟨_,((hx.pow m).mul hy).map (τ.read r),?_⟩
  intro V _ J Q Z t s
  obtain ⟨b,_⟩ := adapted_exists t a (unitFrame R) (e.restrict i)
  rw [← restrict_at_pole τ hO r j,← restrict_at_pole τ hQ r i,
      ← topRead_restrict g a,← topRead_restrict h a,
      topRead_scale (M:=M) (L:=L) Q a b _ _ _ _ u v s,map_mul]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame

/-! An overlap for just one fixed chart suffices for all motions -/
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

section
variable {R₀ : A.C.ideal.subscheme.Opens}
  (hQ : b.atPole O₀) (h : IsAffineOpen O₀)
  (e : LineFrame (conormalBundle A.C.cartier).obj O₀)
  (l : LineFrame (A.fastOn D).obj O₀)
  (ψ : Coord f →+* Γ(A.C.ideal.subscheme,O₀))


def MarkedRows.PointedFast.normalized (D : Div) (P : Powers) (z : ℚ) : Prop :=
  ∀ (O : A.C.ideal.subscheme.Opens) (k : b.atPole O) (d : IsAffineOpen O)
    (e : LineFrame (conormalBundle A.C.cartier).obj O)
    (l : LineFrame (A.fastOn D).obj O),
    ∃ δ : PowerSeries K, IsUnit δ ∧ b.projectiveTop D P z k d e l δ

theorem MarkedRows.PointedFast.normalize {δ : PowerSeries K} (u : IsUnit δ)
    (r : b.projectiveTop D P z hQ h e l δ) : b.normalized D P z := by
  intro O k d e' l'
  obtain ⟨γ,hγ,g⟩ := common_pole_unit (M:=conormalBundle A.C.cartier) (L:=A.fastOn D)
    b.germ P.a.toNat hQ k h d e l e' l'
  refine ⟨γ * δ,hγ.mul u,?_⟩
  intro x w a z₀
  obtain ⟨t,nt,p⟩ := r x w a z₀
  refine ⟨t,nt,?_⟩
  let R := (A.fastChart x D P).model
  have f₀ : b.fastTopAt k d e' l' x w = γ * b.fastTopAt hQ h e l x w :=
    g R.E R.i R.p _ R.short w.val
  rw [f₀,← mul_smul_comm,p,mul_assoc]

include h in
theorem MarkedRows.PointedFast.normalize_on_overlaps
    (v : ∀ w, b.germ.read hQ (ψ w) = b.ρ w)
    (o : ∀ x, A.onFastOverlap e l ψ P x) : b.normalized D P z :=
  b.normalize hQ h e l isUnit_one (b.top_on_overlaps hQ h e l ψ v o)

end

variable {V : A.C.ideal.subscheme.Modules} [V.IsQuasicoherent]
  {D₀ M₀ : InvertibleSheaf A.C.ideal.subscheme} {j₀ : D₀.obj ⟶ V} {q₀ : V ⟶ M₀.obj}
  {z₀ : j₀ ≫ q₀ = 0}
  (B : Pair V O₀) (p : LineFrame (withPole b.cartier).obj O₀)
  (l : LineFrame (A.fastOn D).obj O₀)


def MarkedRows.PointedFast.twoMotions (B : Pair V O₀) (p : LineFrame (withPole b.cartier).obj O₀)
    (j₀ : D₀.obj ⟶ V) : Prop :=
  ∀ᶠ y : K in cofinite,
  ∃ (M₁ : InvertibleSheaf A.C.ideal.subscheme) (j₁ : (withPole b.cartier).obj ⟶ V)
    (q₁ : V ⟶ M₁.obj) (z₁ : j₁ ≫ q₁ = 0),
    (ShortComplex.mk _ _ z₁).ShortExact ∧
    (Scheme.Modules.pullback (A.markAtThree^3).subschemeι).map (j₀ ≫ q₁) = 0 ∧
    ∃ (O : A.C.ideal.subscheme.Opens) (i : O ⟶ O₀) (_ : IsAffineOpen O)
      (h : b.atPole O) (c : Pair V O) (e : LineFrame (conormalBundle A.C.cartier).obj O)
      (u r : Γ(A.C.ideal.subscheme,O))
      (ω : (sectionsFunctor O).obj V →ₗ[Γ(A.C.ideal.subscheme,O)]
        (sectionsFunctor O).obj V →ₗ[Γ(A.C.ideal.subscheme,O)] Γ(A.C.ideal.subscheme,O)),
      SameAtPole b.germ B h c i ∧ b.germ.read h u = PowerSeries.X ∧
      PowerSeries.constantCoeff (b.germ.read h r) = y ∧
      j₁.app O (p.restrict i).section₀ = c true - r • c false ∧
      (∀ w, ω w w = 0) ∧ IsUnit (ω (c false) (c true)) ∧
      ∀ᶠ t in cofinite, MarkedRows.PointedFast.movesByWedge (A:=A) c e ω j₀ u r t

include l in
theorem MarkedRows.PointedFast.pencil_from_two [Infinite K]
    (t₀ : Contact P z) (h : IsAffineOpen O₀) (hQ : b.atPole O₀)
    (d : (ShortComplex.mk _ _ z₀).ShortExact) (r : ℕ)
    (t : rankPair K A.markAtThree (withPole b.cartier) (A.fastOn D) j₀ q₀
      (order z.den z.num.toNat P.a.toNat P.b.toNat) P.a.toNat r)
    (v : b.normalized D P z) (u : b.twoMotions B p j₀) :
    b.pencil D P z r := by
  let _ := Disk.curve_proper A.C
  obtain ⟨P₀⟩ := rational_trace A.meet.symm
  refine pencil_from_motion (L:=A.fastOn D) b.germ B l A.markAtThree
    (b.readsPlane D P z) P₀ t₀ d b.cartier r t p h hQ ?_
  filter_upwards [u] with y j
  obtain ⟨M₁,j₁,q₁,z₁,n,v₀,O,i,g,k,c,e,a,w,ω,f₀,a₀,a₁,a₂,a₃,a₄,a₅⟩ := j
  obtain ⟨δ,nδ,mδ⟩ := v O k g e (l.restrict i)
  exact b.wedge_motionAt k g c e ω B p l t₀ d n v₀ i f₀ a w y a₀ a₁ a₂ a₃ a₄ δ nδ mδ a₅

end
end EPI.Incidence.Coble.TwoWeights.Applications
