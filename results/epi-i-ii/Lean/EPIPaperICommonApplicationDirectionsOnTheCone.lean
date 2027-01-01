import EPIPaperICommonSymmetricNormalizeAtPole
import EPIPaperICommonApplicationOrdinaryActualParameter
import EPIPaperICommonApplicationPencilOnTheCone

/-! The two motions from actual line directions at a general pole of the fixed fast curve -/

/-! The first condition uses only directions of line subbundles evaluated at the marked point -/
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
open CategoryTheory.Limits
open Branch Scheme.IdealSheafData IsLocalRing
variable {K : Type u} [Field K] [X.Over (Spec (.of K))] {J : X.IdealSheafData}
variable (τ : AtTrace (K:=K) J K) (h : τ.g (closedPoint (PowerSeries K)) ∈ U)
attribute [local instance] openAlgebra
variable {M : InvertibleSheaf X} {i : 𝟙_ X.Modules ⟶ V} {q : V ⟶ M.obj} {z : i ≫ q = 0}
variable (d : (ShortComplex.mk _ _ z).ShortExact)
variable (P : J.IsEffectiveCartier) (I : X.IdealSheafData)
open Filter

def poleCoords (b : Pair V U) (p : LineFrame (withPole P).obj U)
    (j : (withPole P).obj ⟶ V) (l : Bool) : K :=
  PowerSeries.constantCoeff (τ.read h (b.repr (j.app U p.section₀) l))

def firstFibre (b : Pair V U) (p : LineFrame (withPole P).obj U) (q : V ⟶ W) : Prop :=
  ∀ᶠ y : K in cofinite,
    ∃ (j : (withPole P).obj ⟶ V) (L : InvertibleSheaf X) (π : V ⟶ L.obj) (w : j ≫ π = 0),
      (ShortComplex.mk _ _ w).ShortExact ∧ (Scheme.Modules.pullback I.subschemeι).map (j ≫ q) = 0 ∧
      poleCoords τ h P b p j false = -y ∧ poleCoords τ h P b p j true = 1

def hitsDirections (i : 𝟙_ X.Modules ⟶ V) (q : V ⟶ M.obj) : Prop :=
  ∀ (U : X.Opens) (h : τ.g (closedPoint (PowerSeries K)) ∈ U),
    IsAffineOpen U → ∀ (b : Pair V U) (p : LineFrame (withPole P).obj U)
      (e : LineFrame M.obj U) (u : Γ(X,U)), τ.read h u = PowerSeries.X →
      (canonicalPole P).app U (1 : Γ(X,U)) = u • p.section₀ →
      i.app U (1 : Γ(X,U)) = -b false → q.app U (b true) = e.section₀ →
      firstFibre τ h P I b p q

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame

/-! Only the fibre of O(Q) to V is required to control the parameter of the first motion -/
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
variable (R : A.C.rows)
  (B : Pair R.E O₀) (p : LineFrame (withPole b.cartier).obj O₀)
  (l : LineFrame (A.fastOn D).obj O₀)

abbrev MarkedRows.PointedFast.directions :=
  hitsDirections (M:=conormalBundle A.C.cartier) b.germ b.cartier (A.markAtThree^3) R.i R.p

theorem MarkedRows.PointedFast.first_at_frame (H : b.directions R)
    (hQ : b.atPole O₀) (g : IsAffineOpen O₀)
    (e : LineFrame (conormalBundle A.C.cartier).obj O₀)
    (u : Γ(A.C.ideal.subscheme,O₀)) (v : b.germ.read hQ u = PowerSeries.X)
    (k : (canonicalPole b.cartier).app O₀ (1 : Γ(A.C.ideal.subscheme,O₀)) = u • p.section₀)
    (w : R.i.app O₀ (1 : Γ(A.C.ideal.subscheme,O₀)) = -B false)
    (t : R.p.app O₀ (B true) = e.section₀) :
    b.firstMotion R B p := by
  filter_upwards [H _ hQ g B p e u v k w t] with y n
  obtain ⟨j,L,π,z₁,s₁,d,y₁,y₂⟩ := n
  obtain ⟨U,f,a,l,c,e',u',r,m₀,m₁,m₂,m₃,m₄,m₅⟩ :=
    first_at_pole (M:=conormalBundle A.C.cartier) b.germ hQ R.short B g e w t p u v
      (canonicalPole b.cartier) k j y y₁ y₂
  exact ⟨L,j,π,z₁,s₁,d,U,f,a,l,c,e',u',r,canonicalPole b.cartier,m₀,m₁,m₂,m₃,m₄,m₅⟩

theorem MarkedRows.PointedFast.pencil_by_directions [Infinite K]
    (x : A.fixedFast) (away : ∀ j, Q ≠ markCoordinate (v j))
    (t₀ : Contact P z) (r : ℕ) (t : b.pureRanks R D P z r)
    (H : b.directions R) : b.pencil D P z r := by
  let _ := Disk.curve_proper A.C
  let _ : QuasiSeparatedSpace A.C.ideal.subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (A.C.ideal.subscheme ↘ Spec (.of K))
  let o := b.germ.g (IsLocalRing.closedPoint (PowerSeries K))
  obtain ⟨U,h,⟨l⟩⟩ := line_around (A.fastOn D) o
  obtain ⟨V,g,⟨w⟩⟩ := line_around (conormalBundle A.C.cartier) o
  obtain ⟨O,a,hQ,i,p,u,v,k⟩ := canonical_pole_chart b.germ
    (show o ∈ U ⊓ V from ⟨h,g⟩) b.cartier b.pole b.uniform
  let e := w.restrict (homOfLE (i.trans inf_le_right))
  obtain ⟨B,t₁,t₂⟩ := signed_exists (M:=conormalBundle A.C.cartier) R.short a e
  exact b.pencil_from_first R B p (l.restrict (homOfLE (i.trans inf_le_left))) x away t₀ a hQ r t
    (b.first_at_frame R B p H hQ a e u v k t₁ t₂)

variable (A)

def MarkedRows.atGeneralPole (O : Fin 2 → K) (D : Div) (P : Powers) (z : ℚ) (d : ℕ) : Prop :=
  ∃ (g : Bin K) (T : Finset K), res f g ≠ 0 ∧
    ∀ (Q : Fin 2 → K), (∀ l, Q ≠ markCoordinate (v l)) → Q ≠ O →
      eval Q f = 0 → eval Q s ≠ 0 → eval Q g ≠ 0 → eval Q s ∉ T →
      ∀ b : A.PointedFast Q, ∃ R : A.C.rows, b.pureRanks R D P z d ∧ b.directions R

def MarkedRows.simultaneous (O : Fin 2 → K) (N : A.G.rows) : Prop :=
  ConeEventually (fun D m => Critical D m →
    let B := EPI.Mixed.select D m
    let u := EPI.Mixed.speed D m
    Prepared v D m B u → FastData D B u →
    A.atGeneralPole O D B u
      (min (finrank K (A.survivingOnFast N D B u)) (fastNeed D B u).toNat))
    EPI.Tail.r (fun _ => 1)

theorem MarkedRows.simultaneous_pencil [Infinite K] (x : A.fixedFast)
    (h : A.simultaneous O N) : A.pencilTest O N := by
  obtain ⟨ε,t,M,k,l⟩ := h
  refine ⟨ε,t,M,k,?_⟩
  intro D m u w c _ _ a r
  obtain ⟨g,T,n,y⟩ := l D m u w c a r
  refine ⟨g,T,n,?_⟩
  intro Q away o f₀ s₀ g₀ t₀ b _
  obtain ⟨R,p,d⟩ := y Q away o f₀ s₀ g₀ t₀ b
  exact b.pencil_by_directions R x away a.ready.contact _ p d

end
end EPI.Incidence.Coble.TwoWeights.Applications
