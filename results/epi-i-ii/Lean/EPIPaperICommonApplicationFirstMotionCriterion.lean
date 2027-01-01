import EPIPaperICommonSymmetricTranslateInRow
import EPIPaperICommonSymmetricDirectionExactThreeP
import EPIPaperICommonApplicationExactPoleReading

/-! Keeping the original inclusion for the second motion and transporting both ranks -/

/-! The leading nonzero parameter already proves transversality for translation by the original section -/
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
variable {M : InvertibleSheaf X} {i : 𝟙_ X.Modules ⟶ V} {q : V ⟶ M.obj} {z : i ≫ q = 0}
variable (d : (ShortComplex.mk _ _ z).ShortExact) (a : 𝟙_ X.Modules ⟶ V)
open Filter
variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
attribute [local instance] openAlgebra
variable (c : Pair V U) (u r : Γ(X,U))
  (old : i.app U (1 : Γ(X,U)) = -(c false))
  (new : a.app U (1 : Γ(X,U)) = u • (c true - r • c false))

theorem unit_at_open {g : 𝟙_ X.Modules ⟶ V} (s : g.app ⊤ (1 : Γ(X,⊤)) = 0) :
    g.app U (1 : Γ(X,U)) = 0 := by
  have b : (𝟙_ X.Modules).presheaf.map U.leTop.op (1 : Γ(X,⊤)) = (1 : Γ(X,U)) :=
    map_one (baseMap U.leTop)
  refine (congrArg (g.app U) b.symm).trans ((g.naturality_apply U.leTop _).trans ?_)
  rw [s,map_zero]

include old new in
theorem translated_vector (t : K) : (translateBy i a t).app U (1 : Γ(X,U)) =
    movingVector c u r (algebraMap K Γ(X,U) t) := by
  rw [translate_value,old,new]
  unfold movingVector
  erw [smul_neg]
  exact (sub_eq_add_neg _ _).symm

include old new d in
theorem projection_nonzero (h : IsAffineOpen U) (e : LineFrame M.obj U) (n : u ≠ 0) :
    (a ≫ q).app ⊤ (1 : Γ(X,⊤)) ≠ 0 := by
  intro g
  obtain ⟨b,_,_,t⟩ := local_wedge d e h
  have l := unit_at_open (U:=U) g
  rw [← wedge_include d a] at l
  have v : areaForm b (i.app U (1 : Γ(X,U))) (a.app U (1 : Γ(X,U))) = 0 :=
    (t a _).symm.trans ((congrArg e.synthesis.symm l).trans (map_zero _))
  have k : a.app U (1 : Γ(X,U)) = movingVector c u r 0 := by
    rw [new,movingVector,zero_smul,sub_zero]
  have x := (determinant_moving c (areaForm b) (area_zero b) u r 0).1
  rw [old,k] at v
  erw [map_neg,LinearMap.neg_apply,x,neg_eq_zero,(area_unit b c).mul_right_eq_zero] at v
  exact n v

open Branch
variable {I : X.IdealSheafData} {D L : InvertibleSheaf X}
  {j : D.obj ⟶ V} {π : V ⟶ L.obj} {n : j ≫ π = 0}

abbrev unitBundle (X : Scheme.{u}) : InvertibleSheaf X :=
  ⟨𝟙_ X.Modules,inferInstance⟩

include d in
theorem direction_back [IsSeparated (X ↘ Spec (.of K))] (P : RationalSection K I)
    (s : (ShortComplex.mk j π n).ShortExact) (m : ℕ)
    (r : (Scheme.Modules.pullback (I^m).subschemeι).map (j ≫ q) = 0) :
    (Scheme.Modules.pullback (I^m).subschemeι).map (i ≫ π) = 0 := by
  obtain ⟨_,⟨a,rfl⟩,ha,_⟩ := Opens.isBasis_iff_nbhd.mp (saturated_cover s M)
    (show P.x (IsLocalRing.closedPoint K) ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨b,y⟩ := adapted_exists d a.affine (unitFrame _) a.twist
  have k := direction_entry (D':=unitBundle X) (M':=M) (j':=i) (q':=q) a.good y z a.affine I r
  exact entry_direction (D:=unitBundle X) (M:=M) (j:=i) (q:=q) y a.good n a.affine I (by
    cases m with
    | zero => simp
    | succ m => exact P.contains ha)
    (reverse_entry a.pair b k)

include d old new in
theorem second_translation [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    (h : IsAffineOpen U) (e : LineFrame M.obj U) (u₀ : u ≠ 0)
    {Y : Scheme.{u}} (f : Y ⟶ X) (p : (Scheme.Modules.pullback f).map (a ≫ q) = 0) :
    ∃ b : Pair V U, ∀ᶠ t : K in cofinite,
      let aₜ := translateBy i a t
      let πₜ := wedgeInRow d aₜ
      (ShortComplex.mk _ _ (wedge_self d aₜ)).ShortExact ∧
      (Scheme.Modules.pullback f).map (i ≫ πₜ) = 0 ∧
      ∀ v, e.synthesis.symm (πₜ.app U v) =
        areaForm b v (movingVector c u r (algebraMap K Γ(X,U) t)) := by
  obtain ⟨b,_,_,w⟩ := local_wedge d e h
  refine ⟨b,?_⟩
  have nz := projection_nonzero d a c u r old new h e u₀
  filter_upwards [cofinite_translate (K:=K) d a nz] with t ht
  refine ⟨ht,?_,?_⟩
  · rw [translated_quotient,p]
  intro v
  exact (w _ _).trans (congrArg (areaForm b v) (translated_vector a c u r old new t))

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame

/-! The second movement may be translation by the original section in a fixed extension -/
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

def MarkedRows.PointedFast.firstMotion : Prop :=
  ∀ᶠ y : K in cofinite,
  ∃ (M₁ : InvertibleSheaf A.C.ideal.subscheme) (j₁ : (withPole b.cartier).obj ⟶ R.E)
    (q₁ : R.E ⟶ M₁.obj) (z₁ : j₁ ≫ q₁ = 0),
    (ShortComplex.mk _ _ z₁).ShortExact ∧
    (Scheme.Modules.pullback (A.markAtThree^3).subschemeι).map (j₁ ≫ R.p) = 0 ∧
    ∃ (O : A.C.ideal.subscheme.Opens) (i : O ⟶ O₀) (_ : IsAffineOpen O)
      (h : b.atPole O) (c : Pair R.E O) (_ : LineFrame (conormalBundle A.C.cartier).obj O)
      (u r : Γ(A.C.ideal.subscheme,O)) (k : 𝟙_ A.C.ideal.subscheme.Modules ⟶ (withPole b.cartier).obj),
      SameAtPole b.germ B h c i ∧ b.germ.read h u = PowerSeries.X ∧
      PowerSeries.constantCoeff (b.germ.read h r) = y ∧
      R.i.app O (1 : Γ(A.C.ideal.subscheme,O)) = -c false ∧
      k.app O (1 : Γ(A.C.ideal.subscheme,O)) = u • (p.restrict i).section₀ ∧
      j₁.app O (p.restrict i).section₀ = c true - r • c false

theorem MarkedRows.PointedFast.second_from_first [Infinite K] (a : b.firstMotion R B p) :
    b.twoMotions (D₀:=unitBundle _) B p R.i := by
  let _ := A.integralF
  let _ := A.smoothF
  let _ := Disk.curve_proper A.C
  obtain ⟨P₀⟩ := rational_trace A.meet.symm
  filter_upwards [a] with y h
  obtain ⟨M₁,j₁,q₁,z₁,s,t,O,i,g,hQ,c,e,u,r,k,m,w,hy,d,f,n⟩ := h
  have s₀ : (k ≫ j₁).app O (1 : Γ(A.C.ideal.subscheme,O)) = u • (c true - r • c false) := by
    exact (congrArg (j₁.app O) f).trans ((j₁.app_smul _ _).trans (congrArg (u • ·) n))
  have a₀ : u ≠ 0 := by
    intro z
    rw [z,map_zero] at w
    exact PowerSeries.X_ne_zero w.symm
  let j := (A.markAtThree^3).subschemeι
  have z : (Scheme.Modules.pullback j).map ((k ≫ j₁) ≫ R.p) = 0 := by
    rw [Category.assoc,Functor.map_comp,t,Limits.comp_zero]
  obtain ⟨b₀,x⟩ := second_translation (K:=K) (M:=conormalBundle A.C.cartier)
    R.short (k ≫ j₁) c u r d s₀ g e a₀ j z
  have back := direction_back (M:=conormalBundle A.C.cartier) (D:=withPole b.cartier)
    R.short P₀ s 3 t
  refine ⟨M₁,j₁,q₁,z₁,s,back,O,i,g,hQ,c,e,u,r,areaForm b₀,m,w,hy,n,area_zero b₀,area_unit b₀ c,?_⟩
  filter_upwards [x] with t ht
  exact ⟨translateBy R.i (k ≫ j₁) t,wedgeInRow (M:=conormalBundle A.C.cartier) R.short _,
    wedge_self (M:=conormalBundle A.C.cartier) R.short _,ht⟩

def MarkedRows.PointedFast.pureRanks (D : Div) (P : Powers) (z : ℚ) (r : ℕ) : Prop :=
  rankPair (D₀:=unitBundle _) (M₀:=conormalBundle A.C.cartier)
    K A.markAtThree (withPole b.cartier) (A.fastOn D) R.i R.p
    (order z.den z.num.toNat P.a.toNat P.b.toNat) P.a.toNat r

include l in
theorem MarkedRows.PointedFast.pencil_from_first [Infinite K]
    (x : A.fixedFast) (away : ∀ j, Q ≠ markCoordinate (v j))
    (t₀ : Contact P z) (h : IsAffineOpen O₀) (hQ : b.atPole O₀)
    (r : ℕ) (t : b.pureRanks R D P z r) (u : b.firstMotion R B p) :
    b.pencil D P z r :=
  b.pencil_from_two (D₀:=unitBundle _) (M₀:=conormalBundle A.C.cartier)
    B p l t₀ h hQ R.short r t (b.from_fixed x away D P z) (b.second_from_first R B p u)

end
end EPI.Incidence.Coble.TwoWeights.Applications
