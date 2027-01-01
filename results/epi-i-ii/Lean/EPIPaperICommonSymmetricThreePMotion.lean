import EPIPaperICommonSymmetricSaturatedPolar
import EPIPaperICommonSymmetricDirectionThreeP
import EPIPaperICommonSymmetricSaturatedBinary
import EPIPaperILocalProduct

/-! I §6. Both ranks and the moving initial form in one length-three filtration -/

/-! A single reference line suffices for every general member of the pencil -/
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

variable [V.IsQuasicoherent]

open Branch EPI.MovingZero
open scoped Polynomial
variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
variable {I I₀ : X.IdealSheafData} {u₀ : ℕ → ℕ}
variable (τ : AtTrace (K:=K) I₀ K)
  (hQ : τ.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ U)
  (h : IsAffineOpen U) (b : Pair V U) (l : LineFrame L.obj U)
attribute [local instance] openAlgebra

open EPIPaperI.ActualInitialWeightIdeals Module
open TauCeti.AlgebraicGeometry (FiniteLocallyFreeSheaf)


open Filter
variable (I : X.IdealSheafData) (e : LineFrame D.obj U)
variable (R : PowerSeries K → PowerSeries K → Submodule K (Binary K) → K → Prop)

open EPI.Mixed
variable {D₀ M₀ : InvertibleSheaf X} {j₀ : D₀.obj ⟶ V} {q₀ : V ⟶ M₀.obj}
  {z₀ : j₀ ≫ q₀ = 0} {P : Powers} {z₁ : ℚ}
  [IsSeparated (X ↘ Spec (.of K))]


def motionAt (e : LineFrame D.obj U) (j₀ : D₀.obj ⟶ V) (q₀ : V ⟶ M₀.obj)
    (u₀ : ℕ → ℕ) (a : ℕ) (y : K) : Prop :=
  ∃ (M' : InvertibleSheaf X) (j' : D.obj ⟶ V) (q' : V ⟶ M'.obj) (z' : j' ≫ q' = 0),
    (ShortComplex.mk _ _ z').ShortExact ∧
    (pullback (I^3).subschemeι).map (j₀ ≫ q') = 0 ∧
    ∃ (O : X.Opens) (f : O ⟶ U) (g : IsAffineOpen O) (c : Pair V O)
      (hO : τ.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ O),
      SameAtPole τ b hO c f ∧
      ∃ (r : Γ(X,O)) (γ : PowerSeries K), PowerSeries.constantCoeff (τ.read hO r) = y ∧
        j'.app O (e.restrict f).section₀ = c true - r • c false ∧ IsUnit γ ∧
        ∀ᶠ t in cofinite, R γ (τ.read hO r)
          ((actualSaturatedWeightedSections (K:=K) j₀ q₀ I u₀ a L.obj).map
            (actualNativeFormalBinary τ hO g c (l.restrict f) a)) t

theorem motionAt.pencil (p : RationalSection K I) (s : Contact P z₁)
    (a : (ShortComplex.mk _ _ z₀).ShortExact) {y : K}
    (r : motionAt τ b l I R e j₀ q₀ (order z₁.den z₁.num.toNat P.a.toNat P.b.toNat) P.a.toNat y) :
    pencilAt τ b l I R e (order z₁.den z₁.num.toNat P.a.toNat P.b.toNat) P.a.toNat
      (actualSaturatedWeightedSections (K:=K) j₀ q₀ I
        (order z₁.den z₁.num.toNat P.a.toNat P.b.toNat) (P.a.toNat-1) (D.obj ⊗ L.obj)) y := by
  obtain ⟨M',j',q',z',a',f,O,i,g,c,hO,u,x,γ,w,hx,hγ,t⟩ := r
  refine ⟨M',j',q',z',a',?_,O,i,g,c,hO,u,x,γ,w,hx,hγ,?_⟩
  · exact (three_P p (D ⊗ L) a a' f s _).symm.le
  rw [← three_P p L a a' f s]
  exact t

def rankPair (K : Type u) [Field K] [X.Over (Spec (.of K))] (I : X.IdealSheafData)
    (D L : InvertibleSheaf X) (j : D₀.obj ⟶ V) (q : V ⟶ M₀.obj)
    (u₀ : ℕ → ℕ) (a d : ℕ) : Prop :=
  weighted j q I u₀ (a-1) L.obj = ⊥ ∧
  finrank K (actualSaturatedWeightedSections (K:=K) j q I u₀ (a-1) (D.obj ⊗ L.obj)) + d ≤ a

theorem rankPair.transport (p : RationalSection K I) (s : Contact P z₁)
    (a : (ShortComplex.mk _ _ z₀).ShortExact) (a' : (ShortComplex.mk _ _ z).ShortExact)
    (r : (pullback (I^3).subschemeι).map (j₀ ≫ q) = 0) (d : ℕ)
    (t : rankPair K I D L j₀ q₀ (order z₁.den z₁.num.toNat P.a.toNat P.b.toNat) P.a.toNat d) :
    rankPair K I D L j q (order z₁.den z₁.num.toNat P.a.toNat P.b.toNat) P.a.toNat d := by
  unfold rankPair
  erw [← weighted_by_direction p L a a' r (mono_order _ _ _ _) (order_step (contact_three s).le _ _),
      ← three_P p (D ⊗ L) a a' r s]
  exact t

theorem pencil_from_motion [Infinite K]
    (p : RationalSection K I) (s : Contact P z₁) (a : (ShortComplex.mk _ _ z₀).ShortExact)
    (c : (centre K ≫ τ.g).ker.IsEffectiveCartier) (d : ℕ)
    (t : rankPair K I (withPole c) L j₀ q₀
      (order z₁.den z₁.num.toNat P.a.toNat P.b.toNat) P.a.toNat d)
    (e : LineFrame (withPole c).obj U) (h : IsAffineOpen U)
    (hQ : τ.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ U)
    (r : ∀ᶠ y in cofinite, motionAt τ b l I R e j₀ q₀
      (order z₁.den z₁.num.toNat P.a.toNat P.b.toNat) P.a.toNat y) :
    nativePencil (L:=L) τ I R c z₁.num.toNat z₁.den P.a.toNat P.b.toNat d := by
  obtain ⟨_,M',j',q',z',a',f,_⟩ := r.exists
  have m := rankPair.transport I p s a a' f d t
  refine ⟨V,inferInstance,M',j',q',z',a',m.1,m.2,U,h,b,e,l,hQ,?_⟩
  erw [← three_P p (withPole c ⊗ L) a a' f s]
  filter_upwards [r] with y u
  exact motionAt.pencil τ b l I e R p s a u

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame

/-! Read a homogeneous monomial in the two moving quotient coordinates -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open EPI.MovingZero Polynomial
variable {K : Type*} [Field K] (r : PowerSeries K) (t : K)
variable {m i : ℕ}

theorem read_X :
    Binary.read r 1 t X = PowerSeries.X * r + PowerSeries.C t := by
  simpa only [map_one,one_mul,sub_add_cancel,add_comm (PowerSeries.C t),mul_comm r] using Binary.read_one r t 1 r

theorem read_power (e : i ≤ m) :
    Binary.read r m t (X ^ i) =
      (PowerSeries.X * r + PowerSeries.C t)^i * PowerSeries.X^(m-i) := by
  induction m, e using Nat.le_induction with
  | base =>
    rw [Binary.read_power r t (show (X : Binary K).natDegree ≤ 1 by simp),
      read_X,Nat.sub_self,pow_zero,mul_one]
  | succ m d h =>
    rw [Binary.read_grow r t (by simpa using d),h,show m+1-i=m-i+1 by omega,pow_succ]
    ring

theorem read_form {A : Type*} [CommRing A] (φ : A →+* PowerSeries K) (v : Fin (m+1) → A) :
    Binary.read r m t (form (C.comp φ) 1 X v) =
      form φ PowerSeries.X (PowerSeries.X * r + PowerSeries.C t) v := by
  simp only [form,map_sum,RingHom.comp_apply,one_pow,mul_one,Binary.read_scalar]
  exact Finset.sum_congr rfl fun j _ => congrArg (φ (v j) * ·) (read_power r t (by omega))

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame

/-! The moving determinant quotient agrees with the actual formal binary read, including the mixed terms -/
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

variable [V.IsQuasicoherent]

open Branch EPI.MovingZero
open scoped Polynomial
variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
variable {I I₀ : X.IdealSheafData} {u₀ : ℕ → ℕ}
variable (τ : AtTrace (K:=K) I₀ K)
  (hQ : τ.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ U)
  (h : IsAffineOpen U) (b : Pair V U) (l : LineFrame L.obj U)
attribute [local instance] openAlgebra

open EPIPaperI.ActualInitialWeightIdeals Module
open TauCeti.AlgebraicGeometry (FiniteLocallyFreeSheaf)


open Filter
variable (I : X.IdealSheafData) (e : LineFrame D.obj U)
variable (R : PowerSeries K → PowerSeries K → Submodule K (Binary K) → K → Prop)

open EPI.Mixed
variable {D₀ M₀ : InvertibleSheaf X} {j₀ : D₀.obj ⟶ V} {q₀ : V ⟶ M₀.obj}
  {z₀ : j₀ ≫ q₀ = 0} {P : Powers} {z₁ : ℚ}
  [IsSeparated (X ↘ Spec (.of K))]


omit [IsSeparated (X ↘ Spec (.of K))] in
theorem native_read (r : Γ(X,U)) (t : K) (s : Γ(symPow V m ⊗ L.obj,⊤)) :
    Binary.read (τ.read hQ r) m t (actualNativeFormalBinary τ hQ h b l m s) =
      form (τ.read hQ) PowerSeries.X (PowerSeries.X * τ.read hQ r + PowerSeries.C t)
        (coords h b l s) := by
  rw [native_as_form,read_form]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
