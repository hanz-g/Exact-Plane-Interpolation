import EPIPaperICommonFibreNormalizationDescent

/-! I, §7.5. Transfer the desired direction on the third infinitesimal neighbourhood and nonvanishing through the conductor. -/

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
/-! The marked reading descends from the normalized chart by injectivity of the normalization unit. -/
open Polynomial
variable {K : Type u} [Field K] {O : Y.Opens}
    {v : Γ(T,U)} {b : Pair V U} {φ : Polynomial K →+* Γ(X,U)}
    {a : SplitChart K (lifted g T) (lifted g V) O}

structure MarkChart (a : SplitChart K (lifted g T) (lifted g V) O)
    (v : Γ(T,U)) (b : Pair V U) (φ : Polynomial K →+* Γ(X,U)) where
  i : g ⁻¹ᵁ U ⟶ O
  gen : sectionMap g T U v = (lifted g T).presheaf.map i.op a.v.section₀
  basis : ∀ c : Bool, sectionMap g V U (b c) = (lifted g V).presheaf.map i.op (a.b c)
  ring : (g.app U).hom.comp φ = a.poly i

theorem mark_inj [Mono (inclusion g V)] (U : X.Opens) :
    Function.Injective (sectionMap g V U) :=
  (ModuleCat.mono_iff_injective ((sectionsFunctor U).map (inclusion g V))).mp (by infer_instance)

theorem MarkChart.read [Mono (inclusion g V)] (h : MarkChart g a v b φ)
    {j : T ⟶ V} {f p : Polynomial K} (r : a.Displays ((pullback g).map j) f p) :
    j.app U v = φ f • b false + φ p • b true := by
  apply mark_inj g
  have eq : ((pullback g).map j).app (g ⁻¹ᵁ U) (sectionMap g T U v) =
      sectionMap g V U (j.app U v) := g.pullbackSections_naturality T U j v
  rw [← eq,h.gen,Hom.naturality_apply]
  change ((pullback g).map j).app O a.v.section₀ = (a.column f p).s at r
  rw [r,a.column_map,_root_.map_add,map_smulₛₗ,map_smulₛₗ,h.basis,h.basis]
  have e (q : Polynomial K) : (g.app U).hom (φ q) = a.poly h.i q := DFunLike.congr_fun h.ring q
  rw [e,e]
  rfl
end

section
/-! The descent of a primitive interpolating line uses only the two equality tests in the actual node fibres and the normalization exact sequence. -/
open TauCeti.AlgebraicGeometry Presented EPI.FastChain.Interpolation Polynomial
variable {K : Type u} [Field K] {O W : Y.Opens} {Z : Scheme.{u}}
    {B : InvertibleSheaf X} {v : Γ(B.obj,U)} {b : Pair V U}
    {φ : Polynomial K →+* Γ(X,U)}
    {a : SplitChart K (lifted g B.obj) (lifted g V) O}
    {c : SplitChart K (lifted g B.obj) (lifted g V) W}
    {d e : ℕ}

theorem conductor_line [V.IsQuasicoherent] [Infinite K] [Mono (inclusion g V)]
    (surj : Function.Surjective g) (s t : NodePair g Z) (ex : (s.conductor t V).Exact)
    (tr : a.Transition c d e) (cov : O ⊔ W = ⊤) (hd : 7 ≤ d) (he : 7 ≤ e)
    (x : Option (Fin 4) → K) (inj : Function.Injective x)
    (A D : Fin 4 → K) (unit : ∀ i, A i ≠ 0 ∨ D i ≠ 0)
    (nodes : ∀ j : lifted g B.obj ⟶ lifted g V, ∀ f p : Polynomial K, a.Displays j f p →
      (∀ i, f.eval (x (some i)) = A i ∧ p.eval (x (some i)) = D i) →
      s.Matches j ∧ t.Matches j)
    (h : MarkChart g a v b φ)
    {q r : Polynomial K} (z : q.eval (x none) ≠ 0 ∨ r.eval (x none) ≠ 0)
    (w : Pair V U) (I : Ideal Γ(X,U)) (u : φ (Polynomial.X - C (x none)) ∈ I)
    (dir : w.repr (φ q • b false + φ r • b true) true ∈ I^3) :
    ∃ j : B.obj ⟶ V, FibreNonzero (B:=B) j ∧ w.repr (j.app U v) true ∈ I^3 := by
  obtain ⟨j,f,p,free,reg,_,j₁,j₂,y⟩ :=
    SplitChart.Transition.interpolate (B:=lineOn g B) tr cov hd he x inj A D unit z
  obtain ⟨k,hk,_⟩ := (s.unique_descent t ex j).mpr (nodes j f p reg y)
  refine ⟨k,nonzero_cover (B:=B) g surj ?_,?_⟩
  · rw [hk]
    exact free
  · have m := h.read g (j:=k) (f:=f) (p:=p) (hk.symm ▸ reg)
    rw [m]
    exact mark_transfer φ I 3 b w u j₁ j₂ dir
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
