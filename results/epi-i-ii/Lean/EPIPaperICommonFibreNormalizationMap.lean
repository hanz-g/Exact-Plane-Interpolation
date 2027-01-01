import EPIPaperICommonFibreTwoOpenGluing

/-! I, §7.5. Diagonal transition for a split bundle on two affine charts gives a fibrewise nonzero sheaf morphism with compatible values and a prescribed jet. -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
open scoped TensorProduct AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {U : X.Opens} {V T : X.Modules}
    {m : ℕ} (g : Y ⟶ X)


section
/-! The change of coordinate on the overlap need only be checked on constants and the affine parameter. -/
open Polynomial
variable {K : Type u} [Field K] {O : X.Opens} {d e : ℕ} {f p : Polynomial K}

section
variable {R : Type u} [CommRing R] (φ ψ : Polynomial K →+* R)

theorem chart_eval (φ : Polynomial K →+* R) (f : Polynomial K) :
    eval₂ (φ.comp C) (φ Polynomial.X) f = φ f := by
  have h : eval₂RingHom (φ.comp C) (φ Polynomial.X) = φ := by
    apply Polynomial.ringHom_ext
    · intro a
      simp
    · simp
  exact DFunLike.congr_fun h f

theorem chart_reflect (c : ψ.comp C = φ.comp C) [Invertible (φ Polynomial.X)]
    (t : ψ Polynomial.X = ⅟(φ Polynomial.X)) (df : f.natDegree ≤ d) :
    ψ (reflect d f) * (φ Polynomial.X) ^ d = φ f := by
  have h := chart_eval ψ (reflect d f)
  rw [c,t] at h
  rw [← h,eval₂_reflect_mul_pow _ _ _ _ df,chart_eval]

theorem scale_reflect {M : Type u} [AddCommGroup M] [Module R M]
    (c : ψ.comp C = φ.comp C) [Invertible (φ Polynomial.X)]
    (t : ψ Polynomial.X = ⅟(φ Polynomial.X)) (df : f.natDegree ≤ d)
    {a b : M} {r : R} (z : r • b = (φ Polynomial.X) ^ d • a) :
    φ f • a = r • (ψ (reflect d f) • b) := by
  rw [smul_comm r, z, ← mul_smul, chart_reflect φ ψ c t df]
end
end

section
/-! A diagonal transition for Hom from the given line to the two split summands. -/
open Polynomial
variable {K : Type u} [Field K] {O : X.Opens} {d e : ℕ} {f p : Polynomial K}

structure SplitChart (K : Type u) [Field K] (T V : X.Modules) (U : X.Opens) where
  aff : IsAffineOpen U
  v : LineFrame T U
  b : Pair V U
  φ : Polynomial K →+* Γ(X,U)

namespace SplitChart
variable (a : SplitChart K T V U) (b : SplitChart K T V O)

def column (f p : Polynomial K) : ChartColumn T V U where
  e := a.v
  s := a.φ f • a.b false + a.φ p • a.b true

abbrev left (U O : X.Opens) : U ⊓ O ⟶ U := homOfLE inf_le_left
abbrev right (U O : X.Opens) : U ⊓ O ⟶ O := homOfLE inf_le_right

abbrev poly (a : SplitChart K T V U) {W : X.Opens} (i : W ⟶ U) :
    Polynomial K →+* Γ(X,W) := (baseMap i).comp a.φ

structure Transition (d e : ℕ) where
  r : Γ(X,U ⊓ O)
  inv : Invertible (a.poly (left U O) Polynomial.X)
  const : (b.poly (right U O)).comp C = (a.poly (left U O)).comp C
  reciprocal : letI := inv; b.poly (right U O) Polynomial.X = ⅟(a.poly (left U O) Polynomial.X)
  line : T.presheaf.map (left U O).op a.v.section₀ =
    r • T.presheaf.map (right U O).op b.v.section₀
  change : ∀ i : Bool, r • V.presheaf.map (right U O).op (b.b i) =
    (a.poly (left U O) Polynomial.X) ^ (if i then e else d) •
      V.presheaf.map (left U O).op (a.b i)

theorem column_map {W : X.Opens} (i : W ⟶ U) (f p : Polynomial K) :
    V.presheaf.map i.op (a.column f p).s =
    a.poly i f • V.presheaf.map i.op (a.b false) +
    a.poly i p • V.presheaf.map i.op (a.b true) := by
  change shrink V i (a.φ f • a.b false + a.φ p • a.b true) = _
  rw [_root_.map_add,map_smulₛₗ,map_smulₛₗ]
  rfl

end SplitChart
end

section
/-! Gluing a pair of arbitrary sections with the two prescribed pole bounds, without a coprimality assumption. -/
open Polynomial
variable {K : Type u} [Field K] {O : X.Opens} {d e : ℕ} {f p : Polynomial K}

namespace SplitChart

variable {a : SplitChart K T V U} {b : SplitChart K T V O}

theorem Transition.agrees (h : a.Transition b d e) (hf : f.natDegree ≤ d) (hp : p.natDegree ≤ e) :
    (a.column f p).Agrees (b.column (reflect d f) (reflect e p)) := by
  let _ := h.inv
  apply ChartColumn.agrees_of_smul _ _ (r:=h.r) h.line
  rw [column_map,column_map,smul_add]
  exact congrArg₂ (· + ·)
    (scale_reflect _ _ h.const h.reciprocal hf (h.change false))
    (scale_reflect _ _ h.const h.reciprocal hp (h.change true))

def Displays (a : SplitChart K T V U) (j : T ⟶ V) (f p : Polynomial K) : Prop :=
  j.app U a.v.section₀ = a.φ f • a.b false + a.φ p • a.b true

theorem Transition.realize (h : a.Transition b d e) (cover : U ⊔ O = ⊤)
    (hf : f.natDegree ≤ d) (hp : p.natDegree ≤ e) :
    ∃ j : T ⟶ V, a.Displays j f p ∧ b.Displays j (reflect d f) (reflect e p) :=
  ChartColumn.exists_hom _ _ cover (h.agrees hf hp)

end SplitChart
end

section
/-! Coprimality tests both affine charts including the branches themselves. -/
open Polynomial
variable {K : Type u} [Field K] {O : X.Opens} {d e : ℕ} {f p : Polynomial K}

open TauCeti.AlgebraicGeometry Presented EPI.FastChain.Interpolation
namespace SplitChart

variable {B : InvertibleSheaf X} {a : SplitChart K B.obj V U} {b : SplitChart K B.obj V O}

theorem Displays.reads {j : B.obj ⟶ V} (r : a.Displays j f p) (x : X) (hx : x ∈ U) :
    ReadsAt (B:=B) j x f p :=
  ⟨U,hx,a.aff,a.v.section₀,a.b,a.φ,r⟩

theorem Transition.free_map [V.IsQuasicoherent] (h : a.Transition b d e) (cover : U ⊔ O = ⊤)
    (w : Generating d e f p) :
    ∃ j : B.obj ⟶ V, a.Displays j f p ∧ b.Displays j (reflect d f) (reflect e p) ∧
      FibreNonzero (B:=B) j := by
  obtain ⟨j,r,s⟩ := h.realize cover w.first w.second
  refine ⟨j,r,s,?_⟩
  intro x
  have hx : x ∈ U ⊔ O := by rw [cover]; exact Set.mem_univ _
  rcases (show x ∈ U ∨ x ∈ O from hx) with u|u
  · exact (Displays.reads (B:=B) r x u).nonzero w.affine
  · exact (Displays.reads (B:=B) s x u).nonzero w.infinity

end SplitChart
end

section
/-! On the normalization the requested compatible polynomial column has now been constructed as an actual fibrewise nonzero sheaf morphism. -/
open Polynomial
variable {K : Type u} [Field K] {O : X.Opens} {d e : ℕ} {f p : Polynomial K}

open TauCeti.AlgebraicGeometry Presented EPI.FastChain.Interpolation
namespace SplitChart

variable {B : InvertibleSheaf X} {a : SplitChart K B.obj V U} {b : SplitChart K B.obj V O}

theorem Transition.interpolate [V.IsQuasicoherent] [Infinite K]
    (h : a.Transition b d e) (cover : U ⊔ O = ⊤) (hd : 7 ≤ d) (he : 7 ≤ e)
    (x : Option (Fin 4) → K) (inj : Function.Injective x)
    (A D : Fin 4 → K) (unit : ∀ i, A i ≠ 0 ∨ D i ≠ 0)
    {q r : Polynomial K} (z : q.eval (x none) ≠ 0 ∨ r.eval (x none) ≠ 0) :
    ∃ (j : B.obj ⟶ V) (f p : Polynomial K), FibreNonzero (B:=B) j ∧
      a.Displays j f p ∧ b.Displays j (reflect d f) (reflect e p) ∧
      (Polynomial.X - C (x none)) ^ 3 ∣ f - q ∧
      (Polynomial.X - C (x none)) ^ 3 ∣ p - r ∧
      ∀ i, f.eval (x (some i)) = A i ∧ p.eval (x (some i)) = D i := by
  obtain ⟨f,p,t,u,v,w⟩ := normalization x inj A D unit z hd he
  obtain ⟨j,l,m,n⟩ := Transition.free_map (B:=B) h cover t
  exact ⟨j,f,p,n,l,m,u,v,w⟩

end SplitChart
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
