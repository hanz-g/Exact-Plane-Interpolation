import EPIPaperICommonSymmetricMovingTop
import EPIPaperICommonApplicationWedgeMotion

/-! Transfer the reading at a pole over one affine overlap per test -/

/-! Restriction and change of frames for the highest coefficient -/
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


theorem LineFrame.synthesis_restrict (e : LineFrame T U) (i : O ⟶ U) (x : Γ(T,U)) :
    (e.restrict i).synthesis.symm (shrink T i x) = baseMap i (e.synthesis.symm x) := by
  apply (LinearEquiv.symm_apply_eq _).mpr
  change shrink T i x = baseMap i (e.synthesis.symm x) • shrink T i e.section₀
  exact (congrArg (shrink T i) (e.synthesis.apply_symm_apply x).symm).trans
    (map_smulₛₗ (shrink T i) (e.synthesis.symm x) e.section₀)

theorem eval_restrict (e : LineFrame T U) (i : O ⟶ U)
    (s : SymmetricAlgebra Γ(X,U) ((sectionsFunctor U).obj T)) :
    evalFrame (e.restrict i) (SymmetricAlgebra.mapₛₗ (shrink T i) s) = baseMap i (evalFrame e s) := by
  induction s using SymmetricAlgebra.induction with
  | algebraMap a =>
    rw [SymmetricAlgebra.mapₛₗ_algebraMap,AlgHom.commutes,AlgHom.commutes]
    rfl
  | ι x =>
    rw [SymmetricAlgebra.mapₛₗ_ι]
    exact e.synthesis_restrict i x
  | add x y a b => rw [map_add,map_add,map_add,map_add,a,b]
  | mul x y a b => rw [map_mul,map_mul,map_mul,map_mul,a,b]

theorem topRead_restrict (h : IsAffineOpen U) (g : IsAffineOpen O)
    (e : LineFrame M.obj U) (l : LineFrame T U) (i : O ⟶ U)
    (s : Γ(symPow M.obj m ⊗ T,⊤)) :
    topRead g (e.restrict i) (l.restrict i) s = baseMap i (topRead h e l s) := by
  let x := (frame M.obj h l m).symm ((symPow M.obj m ⊗ T).presheaf.map U.leTop.op s)
  have a : (frame M.obj g (l.restrict i) m).symm
      ((symPow M.obj m ⊗ T).presheaf.map O.leTop.op s) =
      homogeneousSubmoduleMapₛₗ (shrink M.obj i) m x := by
    apply (LinearEquiv.symm_apply_eq _).mpr
    rw [← restrict_frame i h g]
    dsimp only [x]
    rw [LinearEquiv.apply_symm_apply]
    exact (nested _ _ U.leTop i O.leTop).symm
  unfold topRead
  rw [a]
  exact eval_restrict e i x.val

theorem LineFrame.synthesis_scale (e e' : LineFrame T U)
    {a : Γ(X,U)} (r : e.section₀ = a • e'.section₀) (v : Γ(T,U)) :
    e'.synthesis.symm v = a * e.synthesis.symm v := by
  apply (LinearEquiv.symm_apply_eq _).mpr
  have w : e.synthesis.symm v • e.section₀ = v := e.synthesis.apply_symm_apply v
  rw [r,← mul_smul,mul_comm] at w
  exact w.symm

variable [V.IsQuasicoherent]

theorem coords_scale (h : IsAffineOpen U) (b : Pair V U) (l l' : LineFrame T U)
    {u : Γ(X,U)} (r : l.section₀ = u • l'.section₀) (s : Γ(symPow V m ⊗ T,⊤)) :
    coords h b l' s = u • coords h b l s := by
  rw [coords,LinearEquiv.symm_apply_eq,← twisted_scale h l l' u r b]
  exact (reconstruct h b l s).symm

theorem form_scale_value {R : Type*} [CommRing R] (a x y : R) (v : Fin (m+1) → R) :
    form (.id _) x y (a • v) = a * form (.id _) x y v := by
  simp only [form,RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem topRead_scale (q : V ⟶ M.obj) (h : IsAffineOpen U) (b : Pair V U)
    (e e' : LineFrame M.obj U) (l l' : LineFrame L.obj U)
    {a u : Γ(X,U)} (r : e.section₀ = a • e'.section₀) (k : l.section₀ = u • l'.section₀)
    (s : Γ(symPow V m ⊗ L.obj,⊤)) :
    topRead h e' l' ((project q m L.obj).app ⊤ s) =
      a^m * u * topRead h e l ((project q m L.obj).app ⊤ s) := by
  rw [projected_form h b l' q e',projected_form h b l q e,
    coords_scale h b l l' k,e.synthesis_scale e' r,e.synthesis_scale e' r,
    scale_form,form_scale_value,mul_assoc]

variable {η : 𝟙_ X.Modules ⟶ V} {p : η ≫ q = 0}
variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
attribute [local instance] openAlgebra


theorem baseMap_scalar (i : O ⟶ U) (c : K) :
    baseMap i (algebraMap K Γ(X,U) c) = algebraMap K Γ(X,O) c := by
  change X.presheaf.map i.op (X.presheaf.map U.leTop.op (baseRingToGlobalSections K X c)) =
    X.presheaf.map O.leTop.op (baseRingToGlobalSections K X c)
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
  rfl

theorem compare_chart_on_overlap
    (d : (ShortComplex.mk _ _ p).ShortExact)
    (B : Chart η q L.obj) (h : IsAffineOpen U) (e : LineFrame M.obj U) (l : LineFrame L.obj U)
    (g : IsAffineOpen O) (i : O ⟶ U) (k : O ⟶ B.domain)
    (x y : Γ(X,O))
    (a : (e.restrict i).section₀ = x • (B.good.projects.choose.restrict k).section₀)
    (b : (l.restrict i).section₀ = y • (B.twist.restrict k).section₀) (s : Γ(symPow V m ⊗ L.obj,⊤)) :
    baseMap k (coords B.affine B.pair B.twist s (Fin.last m)) =
      x^m * y * baseMap i (topRead h e l ((project q m L.obj).app ⊤ s)) := by
  obtain ⟨v,_⟩ := adapted_exists d g (unitFrame O) (e.restrict i)
  rw [← read_project (z:=p) B _ B.good.projects.choose_spec s,
    ← topRead_restrict B.affine g,← topRead_restrict h g]
  exact topRead_scale q g v _ _ _ _ a b s

theorem scalar_from_overlap [IsIntegral X]
    (d : (ShortComplex.mk _ _ p).ShortExact)
    (B : Chart η q L.obj) (h : IsAffineOpen U) (e : LineFrame M.obj U) (l : LineFrame L.obj U)
    (g : IsAffineOpen O) (n : Nonempty O) (i : O ⟶ U) (k : O ⟶ B.domain)
    (x y : Γ(X,O))
    (a : (e.restrict i).section₀ = x • (B.good.projects.choose.restrict k).section₀)
    (b : (l.restrict i).section₀ = y • (B.twist.restrict k).section₀) (s : Γ(symPow V m ⊗ L.obj,⊤))
    (c : K) (hc : x^m * y = algebraMap K Γ(X,O) c) (w : Γ(X,U))
    (v : baseMap k (coords B.affine B.pair B.twist s (Fin.last m)) = baseMap i w) :
    algebraMap K Γ(X,U) c * topRead h e l ((project q m L.obj).app ⊤ s) = w := by
  have := n
  apply (show Function.Injective (baseMap i) from map_injective_of_isIntegral X i)
  rw [map_mul,baseMap_scalar,← hc,← compare_chart_on_overlap d B h e l g i k x y a b s,v]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame

/-! Overlaps for distinct extension classes need not contain Q or share a common open -/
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

variable {R₀ : A.C.ideal.subscheme.Opens}
  (hQ : b.atPole O₀) (h : IsAffineOpen O₀)
  (e : LineFrame (conormalBundle A.C.cartier).obj O₀)
  (l : LineFrame (A.fastOn D).obj O₀)
  (ψ : Coord f →+* Γ(A.C.ideal.subscheme,O₀))


def MarkedRows.onFastOverlap (P : Powers) (x : A.C.group) : Prop :=
  let ref := (A.fastChart x D P).chart.ref
  ∃ (O : A.C.ideal.subscheme.Opens) (_ : IsAffineOpen O) (_ : Nonempty O)
      (i : O ⟶ O₀) (k : O ⟶ ref.domain) (a u : Γ(A.C.ideal.subscheme,O))
      (c : K), c ≠ 0 ∧
    (e.restrict i).section₀ = a • (ref.good.projects.choose.restrict k).section₀ ∧
    (l.restrict i).section₀ = u • (ref.twist.restrict k).section₀ ∧
    a ^ P.a.toNat * u = algebraMap K Γ(A.C.ideal.subscheme,O) c ∧
    ∀ w, baseMap k ((A.fastChart x D P).chart.φ w) = baseMap i (ψ w)

theorem MarkedRows.PointedFast.top_on_overlaps
    (v : ∀ w, b.germ.read hQ (ψ w) = b.ρ w)
    (o : ∀ x, A.onFastOverlap e l ψ P x) :
    b.projectiveTop D P z hQ h e l 1 := by
  let _ := A.integralF
  intro x y a r
  obtain ⟨O,g,n,i,k,d₀,u,c,hc,hx,hu,d,hφ⟩ := o x
  let B := A.fastChart x D P
  have a₀ := scalar_from_overlap (M:=conormalBundle A.C.cartier) (L:=A.fastOn D)
    B.model.short B.chart.ref h e l g n i k d₀ u hx hu y.val c d (ψ a)
    ((congrArg (baseMap k) r).trans (hφ a))
  refine ⟨c,hc,?_⟩
  have w := congrArg (b.germ.read hQ) a₀
  rw [map_mul,b.germ.constant,v] at w
  rw [one_mul,Algebra.smul_def]
  exact w

end
end EPI.Incidence.Coble.TwoWeights.Applications
