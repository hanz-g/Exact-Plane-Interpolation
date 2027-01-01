import EPIPaperICommonFibreBranchReadings

/-! I, §7.5. Choose compatible nonzero target vectors on the four rational branches and obtain a primitive line map on the nodal curve. -/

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
/-! Pulling the normalized affine basis to a whole branch gives a genuine basis in the common fibre. -/
open Polynomial
variable {Z : Scheme.{u}} {x : Z ⟶ X} {O : Y.Opens}
    {K : Type u} [Field K]

theorem pair_fibre_top [V.IsQuasicoherent] [IsAffine Y]
    (ha : IsAffineOpen U) (b : Pair V U) (h : ⊤ ≤ g ⁻¹ᵁ U) :
    ∃ c : Pair (lifted g V) ⊤, ∀ i, g.pullbackSectionsLE V U ⊤ h (b i) = c i := by
  have aux : ∀ W : Y.Opens, ∀ hw : W = g ⁻¹ᵁ U, IsAffineOpen W →
      ∃ c : Pair (lifted g V) W, ∀ i, g.pullbackSectionsLE V U W hw.le (b i) = c i := by
    rintro _ rfl aff
    obtain ⟨c,hc⟩ := pair_fibre g ha aff b
    refine ⟨c,fun i => ?_⟩
    exact (g.pullbackSectionsLE_self V U (b i)).trans (hc i)
  exact aux ⊤ (top_unique h).symm (isAffineOpen_top Y)

namespace OverBranch
variable {g} (s : OverBranch g x) (h : ⊤ ≤ s.y ⁻¹ᵁ O)
    (a : SplitChart K (lifted g T) (lifted g V) O)

theorem sample_basis [V.IsQuasicoherent] [IsAffine Z] :
    ∃ c : Pair (lifted x V) ⊤, ∀ i, s.sample h V (a.b i) = c i := by
  obtain ⟨c,hc⟩ := pair_fibre_top s.y a.aff a.b h
  refine ⟨pairVia c (s.cmp.symm.app V), fun i => ?_⟩
  exact congrArg ((s.cmp.inv.app V).app ⊤) (hc i)

end OverBranch
end

section
/-! A rational affine branch carries the source frame and the two coefficient scalars. Every target vector has coordinates over the ground field. -/
open Polynomial
variable {Z : Scheme.{u}} {x : Z ⟶ X} {O : Y.Opens}
    {K : Type u} [Field K]

namespace OverBranch
variable {g} {s : OverBranch g x} {a : SplitChart K (lifted g T) (lifted g V) O}
    {t : K}

structure Located (s : OverBranch g x) (a : SplitChart K (lifted g T) (lifted g V) O)
    (t : K) where
  hit : ⊤ ≤ s.y ⁻¹ᵁ O
  at_X : s.chartRing hit a Polynomial.X = s.chartRing hit a (C t)
  rational : Function.Surjective ((s.chartRing hit a).comp C)

theorem Located.image_surj [V.IsQuasicoherent] [IsAffine Z] (p : s.Located a t)
    (w : Γ(lifted x V,⊤)) : ∃ A D, s.image p.hit a A D = w := by
  obtain ⟨c,hc⟩ := s.sample_basis p.hit a
  obtain ⟨A,hA⟩ := p.rational (c.repr w false)
  obtain ⟨D,hD⟩ := p.rational (c.repr w true)
  change s.chartRing p.hit a (C A) = c.repr w false at hA
  change s.chartRing p.hit a (C D) = c.repr w true at hD
  refine ⟨A,D,?_⟩
  rw [image,hc,hc,hA,hD]
  have y := c.sum_repr w
  rw [Fintype.sum_bool,add_comm] at y
  exact y

theorem image_zero (s : OverBranch g x) (h : ⊤ ≤ s.y ⁻¹ᵁ O)
    (a : SplitChart K (lifted g T) (lifted g V) O) :
    s.image h a 0 0 = 0 := by
  simp only [image,map_zero,zero_smul,add_zero]

end OverBranch
end

section
/-! The two values at a node can be chosen compatibly and nonzero for any two rational marked branches. -/
open Polynomial
variable {Z : Scheme.{u}} {x : Z ⟶ X} {O : Y.Opens}
    {K : Type u} [Field K]

variable [Nontrivial Γ(Z,⊤)]

theorem LineFrame.choose_scale {L : Z.Modules} (p q : LineFrame L ⊤) :
    ∃ r : Γ(Z,⊤), r ≠ 0 ∧ p.section₀ = r • q.section₀ := by
  obtain ⟨r,e⟩ := q.at_self.surjective p.section₀
  refine ⟨r,?_,e.symm⟩
  intro hr
  change r • q.section₀ = p.section₀ at e
  rw [hr,zero_smul] at e
  have v : (1 : Γ(Z,⊤)) = 0 := p.at_self.injective (by
    rw [one_smul,zero_smul,e])
  exact one_ne_zero v

namespace NodePair
variable {g} (s : NodePair g Z) (a : SplitChart K (lifted g T) (lifted g V) O)

theorem choose_values [V.IsQuasicoherent] [IsAffine Z] {t u : K}
    (l : s.l.Located a t) (r : s.r.Located a u) :
    ∃ A D E F : K, (A ≠ 0 ∨ D ≠ 0) ∧ (E ≠ 0 ∨ F ≠ 0) ∧
      Nonempty (s.Compatible a t u A D E F) := by
  obtain ⟨v,hv,e⟩ := (s.l.fibreFrame l.hit a.v).choose_scale (s.r.fibreFrame r.hit a.v)
  obtain ⟨b,_⟩ := s.r.sample_basis r.hit a
  obtain ⟨A,D,w⟩ := l.image_surj (v • b false)
  obtain ⟨E,F,z⟩ := r.image_surj (b false)
  refine ⟨A,D,E,F,?_,?_,⟨⟨l.hit,r.hit,l.at_X,r.at_X,v,e,by rw [w,z]; rfl⟩⟩⟩
  · by_contra! k
    rw [k.1,k.2,OverBranch.image_zero] at w
    have e' : v • b false = 0 := w.symm
    have h := congrArg b.repr e'
    rw [b.repr.map_smul,b.repr_self,map_zero] at h
    exact hv (by simpa [Finsupp.single_apply] using DFunLike.congr_fun h false)
  · by_contra! k
    rw [k.1,k.2,OverBranch.image_zero] at z
    exact b.ne_zero false z.symm

end NodePair
end

section
/-! Four distinct rational branch coordinates suffice. There are no compatibility hypotheses on any polynomial column or on four preselected vectors. -/
open TauCeti.AlgebraicGeometry Presented EPI.FastChain.Interpolation Polynomial
variable {K : Type u} [Field K] {O W : Y.Opens} {Z : Scheme.{u}}
    {B : InvertibleSheaf X} {v : Γ(B.obj,U)} {b : Pair V U}
    {φ : Polynomial K →+* Γ(X,U)}
    {a : SplitChart K (lifted g B.obj) (lifted g V) O}
    {c : SplitChart K (lifted g B.obj) (lifted g V) W}
    {d e : ℕ}

theorem rational_conductor_line [IsAffine Z] [Nontrivial Γ(Z,⊤)] [V.IsQuasicoherent] [Infinite K] [Mono (inclusion g V)]
    (surj : Function.Surjective g) (s t : NodePair g Z) (ex : (s.conductor t V).Exact)
    (tr : a.Transition c d e) (cov : O ⊔ W = ⊤) (hd : 7 ≤ d) (he : 7 ≤ e)
    (x : Option (Fin 4) → K) (inj : Function.Injective x)
    (s₀ : s.l.Located a (x (some 0))) (s₁ : s.r.Located a (x (some 1)))
    (t₀ : t.l.Located a (x (some 2))) (t₁ : t.r.Located a (x (some 3)))
    (h : MarkChart g a v b φ)
    {q r : Polynomial K} (z : q.eval (x none) ≠ 0 ∨ r.eval (x none) ≠ 0)
    (w : Pair V U) (I : Ideal Γ(X,U)) (u : φ (Polynomial.X - C (x none)) ∈ I)
    (dir : w.repr (φ q • b false + φ r • b true) true ∈ I^3) :
    ∃ j : B.obj ⟶ V, FibreNonzero (B:=B) j ∧ w.repr (j.app U v) true ∈ I^3 := by
  obtain ⟨A₀,D₀,A₁,D₁,h₀,h₁,⟨cs⟩⟩ := s.choose_values a s₀ s₁
  obtain ⟨A₂,D₂,A₃,D₃,h₂,h₃,⟨ct⟩⟩ := t.choose_values a t₀ t₁
  let A : Fin 4 → K := ![A₀,A₁,A₂,A₃]
  let D : Fin 4 → K := ![D₀,D₁,D₂,D₃]
  refine conductor_line (B:=B) g surj s t ex tr cov hd he x inj A D ?_ ?_ h z w I u dir
  · intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
  · intro j f p hj e
    exact ⟨s.matches_of_compatible a cs hj (e 0) (e 1),
      t.matches_of_compatible a ct hj (e 2) (e 3)⟩
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
