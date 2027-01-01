import EPIPaperICommonFirstRankCoarseParameters

/-! I, §§7.1–7.5. The two completed nodes, the ordinary normalization coordinate and the three-jet direction suffice. The scheme-theoretic equation of the mark follows from vanishing there. -/

namespace EPI.FastChain.FirstRank
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (openAlgebra write flag nested)
open LineCover EPI.Moment
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {U : X.Opens}
  {M : X.Modules} {m : ℕ} {w : ℕ → ℕ}
attribute [local instance] openAlgebra

section
/-! I, §7.1. Test the four ordinary coordinates and the actual regular bases, with independent trivializations near the two nodes. -/
open Pole
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap shrink semilinear_coordinates)
variable {z : Fin 3 → K} {O N W : X.Opens}
    {V : ModuleCat.{u} Γ(X,U)} {P Q : Module.Basis Bool Γ(X,U) V}
    {D : Frame M U (Fin (m+1))} {F : Frame M O (Fin (m+1))}
    {α : OpenLine z ≃+* Γ(X,O)}
variable {σ : RatFunc K →+* LaurentSeries K}
variable {p : Γ(X,N)} {ρ : Γ(X,N) →+* PowerSeries K}
open IsLocalRing Specialization EPI.Incidence.Coble.TwistedNode
attribute [local instance] weightModule
variable {x : X} {ι : Type}
variable {c : CompletedNode K M x m} {b : Fin 2} {l : ℕ → ℤ} {d : ℕ}

/-- Data on one of the principal punctured opens at a node.
The transition compares the actual regular coefficients on the cyclic cover. -/
structure Side (F : Frame M O (Fin (m+1))) (α : OpenLine z ≃+* Γ(X,O))
    (c : CompletedNode K M x m) (b : Fin 2) (l : ℕ → ℤ) where
  N : X.Opens
  n : IsAffineOpen N
  hx : x ∈ N
  p : Γ(X,N)
  nonzero : c.branch hx b p ≠ 0
  W : X.Opens
  j : W ⟶ O
  k : W ⟶ N
  e : W = X.basicOpen p
  constants : ∀ t, Bare k (c.coarse hx b) (coordinate (toMark j α) (Polynomial.C t))
    (PowerSeries.C t)
  frame : Coefficients c hx b j k F l

def Side.finite (h : Side F α c b l) (a : K) :=
  Bare h.k (c.coarse h.hx b) (coordinate (toMark h.j α) Polynomial.X)
    (atPoint a Polynomial.X)

def Side.infinite (h : Side F α c b l) :=
  ∃ y, y * coordinate (toMark h.j α) Polynomial.X = 1 ∧
    Bare h.k (c.coarse h.hx b) y PowerSeries.X

theorem point_constant (a t : K) : atPoint a (Polynomial.C t) = PowerSeries.C t := by
  change (Polynomial.taylor a (Polynomial.C t) : Polynomial K) = (PowerSeries.C t : PowerSeries K)
  rw [Polynomial.taylor_C,Polynomial.coe_C]

theorem Side.finite_test [M.IsQuasicoherent] (o : IsAffineOpen O)
    {h : Side F α c b l} {a : K} (v : h.finite a)
    (hd : d ≠ 0) (e : c.s.m = d) :
    ∃ g : BranchChart F α (finiteSeries hd a), g.Tests l := by
  subst d
  refine principal_tests o h.n h.j h.k h.e h.nonzero (fun t => ?_)
    (CompletedNode.at_finite a v) h.frame.transition
  apply CompletedNode.at_finite
  rw [point_constant]
  exact h.constants t

theorem Side.infinity_test [M.IsQuasicoherent] (o : IsAffineOpen O)
    {h : Side F α c b l} (v : h.infinite) (hd : d ≠ 0) (e : c.s.m = d) :
    ∃ g : BranchChart F α (infinitySeries K hd), g.Tests l := by
  subst d
  obtain ⟨y,q,u⟩ := v
  refine principal_tests o h.n h.j h.k h.e h.nonzero (fun t => ?_)
    (CompletedNode.at_infinity u q) h.frame.transition
  apply CompletedNode.at_constant
  rw [point_constant]
  exact h.constants t
end

section
/-! I, §7.1. Read the polynomial coefficients and rule out sections lost by restriction, using precisely the same two completed node models. -/
open Pole
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap shrink semilinear_coordinates)
variable {z : Fin 3 → K} {O N W : X.Opens}
    {V : ModuleCat.{u} Γ(X,U)} {P Q : Module.Basis Bool Γ(X,U) V}
    {D : Frame M U (Fin (m+1))} {F : Frame M O (Fin (m+1))}
    {α : OpenLine z ≃+* Γ(X,O)}
variable {σ : RatFunc K →+* LaurentSeries K}
variable {p : Γ(X,N)} {ρ : Γ(X,N) →+* PowerSeries K}
open IsLocalRing Specialization EPI.Incidence.Coble.TwistedNode
attribute [local instance] weightModule
variable {x : X} {ι : Type}
variable {c : CompletedNode K M x m} {b : Fin 2} {l : ℕ → ℤ} {d : ℕ}
variable {a : Pole.Branches} {E : ℤ} {n : ℕ}

/-- The two nodes of the special fibre, with the regular bases of the
actual sheaf and the four branch parameters. The indices may have been
simultaneously enlarged by a ramified base change. -/
structure FourEnds (F : Frame M O (Fin (m+1))) (α : OpenLine z ≃+* Γ(X,O))
    (a : Pole.Branches) (E : ℤ) where
  aff : IsAffineOpen O
  x : X
  y : X
  firstClosed : IsClosed ({x} : Set X)
  lastClosed : IsClosed ({y} : Set X)
  cover : ∀ t : X, t ≠ x → t ≠ y → t ∈ O
  long : CompletedNode K M x m
  short : CompletedNode K M y m
  index : long.s.m = a.index 0 ∧ long.s.m = a.index 1 ∧ short.s.m = a.index 2
  first : ∃ h : Side F α long 0 (a.left 0), h.finite (z 0)
  second : ∃ h : Side F α long 1 (a.left 1), h.finite (z 1)
  third : ∃ h : Side F α short 0 (a.left 2), h.finite (z 2)
  last : ∃ h : Side F α short 1 (fun i => a.index 2 * E + a.last i), h.infinite

theorem FourEnds.expansion [M.IsQuasicoherent] (A : FourEnds F α a E)
    (j : U ⟶ O) (mark : ∀ r, shrink M j (F r) = reframe D P Q r)
    (h : m+1 = n) : OnBranches D P Q (toMark j α) n a E := by
  apply of_branches j mark h
  · intro i
    fin_cases i
    · exact Side.finite_test A.aff A.first.choose_spec _ A.index.1
    · exact Side.finite_test A.aff A.second.choose_spec _ A.index.2.1
    exact Side.finite_test A.aff A.third.choose_spec _ A.index.2.2
  exact Side.infinity_test A.aff A.last.choose_spec _ A.index.2.2

theorem FourEnds.detect [IsIntegral X] [IsLocallyNoetherian X] [M.IsFinitePresentation]
    (A : FourEnds F α a E) (u : Nonempty U) : DenseDetection M U :=
  detect_two A.aff F A.cover A.firstClosed A.lastClosed A.long A.short u
end

section
/-! I, §7.5. On the four-punctured line any proper ideal containing the coordinate of the mark is its principal ideal. -/
open Pole
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap shrink semilinear_coordinates)
variable {z : Fin 3 → K} {O N W : X.Opens}
    {V : ModuleCat.{u} Γ(X,U)} {P Q : Module.Basis Bool Γ(X,U) V}
    {D : Frame M U (Fin (m+1))} {F : Frame M O (Fin (m+1))}
    {α : OpenLine z ≃+* Γ(X,O)}
variable {σ : RatFunc K →+* LaurentSeries K}
variable {p : Γ(X,N)} {ρ : Γ(X,N) →+* PowerSeries K}
open IsLocalRing Specialization EPI.Incidence.Coble.TwistedNode
attribute [local instance] weightModule
variable {x : X} {ι : Type}
variable {c : CompletedNode K M x m} {b : Fin 2} {l : ℕ → ℤ} {d : ℕ}
open Scheme.IdealSheafData

theorem origin_ideal {R : Type u} [CommRing R] (α : OpenLine z ≃+* R)
    {I : Ideal R} (u : I ≠ ⊤)
    (h : α (algebraMap (Polynomial K) (OpenLine z) Polynomial.X) ∈ I) :
    I = Ideal.span {α (algebraMap (Polynomial K) (OpenLine z) Polynomial.X)} := by
  let φ := α.toRingHom.comp (algebraMap (Polynomial K) (OpenLine z))
  change φ Polynomial.X ∈ I at h
  apply le_antisymm _ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))
  intro x hx
  obtain ⟨n,f,e⟩ := IsLocalization.Away.surj (punctures z) (α.symm x)
  have a := congrArg α e
  rw [map_mul,α.apply_symm_apply] at a
  have v : IsUnit (α (algebraMap (Polynomial K) (OpenLine z) (punctures z) ^ n)) :=
    ((IsLocalization.Away.algebraMap_isUnit (S := OpenLine z) (punctures z)).pow n).map α
  have hf : φ f ∈ I := a ▸ I.mul_mem_right _ hx
  have y : Polynomial.X ∣ f - Polynomial.C (f.eval 0) := by
    simp [Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero]
  have s := I.mem_of_dvd (map_dvd φ y) h
  rw [map_sub] at s
  have r : φ (Polynomial.C (f.eval 0)) ∈ I := by
    simpa only [sub_sub_cancel] using I.sub_mem hf s
  have d : Polynomial.X ∣ f := by
    rw [Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero]
    by_contra t
    exact u (I.eq_top_of_isUnit_mem r (((isUnit_iff_ne_zero.mpr t).map Polynomial.C).map φ))
  rw [Ideal.mem_span_singleton]
  apply (v.dvd_mul_right).mp
  rw [a]
  exact map_dvd φ d
end

section
/-! I, §7.5. Use the original marked ideal. Only vanishing of the normalization coordinate at the mark is required. -/
open Pole
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap shrink semilinear_coordinates)
variable {z : Fin 3 → K} {O N W : X.Opens}
    {V : ModuleCat.{u} Γ(X,U)} {P Q : Module.Basis Bool Γ(X,U) V}
    {D : Frame M U (Fin (m+1))} {F : Frame M O (Fin (m+1))}
    {α : OpenLine z ≃+* Γ(X,O)}
variable {σ : RatFunc K →+* LaurentSeries K}
variable {p : Γ(X,N)} {ρ : Γ(X,N) →+* PowerSeries K}
open IsLocalRing Specialization EPI.Incidence.Coble.TwistedNode
attribute [local instance] weightModule
variable {x : X} {ι : Type}
variable {c : CompletedNode K M x m} {b : Fin 2} {l : ℕ → ℤ} {d : ℕ}
open Scheme.IdealSheafData

theorem marked_parameter [IsIntegral X] (α : OpenLine z ≃+* Γ(X,O))
    (o : IsAffineOpen O) (j : U ⟶ O) (u : IsAffineOpen U)
    (I : X.IdealSheafData) (y : X) (v : y ∈ U) (s : y ∈ I.support)
    (h : α (algebraMap (Polynomial K) (OpenLine z) Polynomial.X) ∈ I.ideal ⟨O,o⟩) :
    coordinate (toMark j α) Polynomial.X ≠ 0 ∧
    ¬ IsUnit (coordinate (toMark j α) Polynomial.X) ∧
    I.ideal ⟨U,u⟩ = Ideal.span {coordinate (toMark j α) Polynomial.X} := by
  have : Nonempty U := ⟨⟨y,v⟩⟩
  have a : I.ideal ⟨O,o⟩ ≠ ⊤ := by
    intro l
    have t := mem_support_iff.mp s ⟨O,o⟩
    exact ((Scheme.mem_zeroLocus_iff _ _ _).mp t 1 (by rw [l]; trivial))
      ((X.basicOpen_of_isUnit isUnit_one).symm ▸ j.le v)
  have eq : I.ideal ⟨U,u⟩ = Ideal.span {coordinate (toMark j α) Polynomial.X} :=
    restrict_parameter j o u (origin_ideal α a h)
  refine ⟨?_,?_,eq⟩
  · intro r
    have l : Function.Injective (baseMap j) := map_injective_of_isIntegral X j
    have g := α.injective ((l (r.trans (map_zero _).symm)).trans (map_zero α).symm)
    have k := congrArg (rational z) g
    rw [rational_eq,map_zero] at k
    exact RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero k
  intro r
  have q := (Scheme.mem_zeroLocus_iff _ _ _).mp (mem_support_iff.mp s ⟨U,u⟩)
    (coordinate (toMark j α) Polynomial.X)
    (by rw [eq]; exact Ideal.subset_span (Set.mem_singleton _))
  exact q ((X.basicOpen_of_isUnit r).symm ▸ v)
end

section
/-! I, §§7–8. Use the actual marking, prescribed direction and the same four completed branches to bound the special fibre. -/
open Pole Specialization
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (shrink)
variable {z : Fin 3 → K} {E : ℤ} {a : Pole.Branches} {I : X.IdealSheafData}
    {D : Frame M U (Fin (m+1))} {u : IsAffineOpen U}

/-- Local charts of the special sheaf with the prescribed direction
on the third thickening of the mark. -/
structure Marked (D : Frame M U (Fin (m+1))) (u : IsAffineOpen U) (I : X.IdealSheafData)
    (z : Fin 3 → K) (a : Pole.Branches) (E : ℤ) where
  O : X.Opens
  j : U ⟶ O
  α : OpenLine z ≃+* Γ(X,O)
  F : Frame M O (Fin (m+1))
  ends : FourEnds F α a E
  center : α (algebraMap (Polynomial K) (OpenLine z) Polynomial.X) ∈ I.ideal ⟨O,ends.aff⟩
  V : ModuleCat.{u} Γ(X,U)
  P : Module.Basis Bool Γ(X,U) V
  Q : Module.Basis Bool Γ(X,U) V
  changes : ∀ r, shrink M j (F r) = reframe D P Q r
  direction : Q.repr (P true - P false) true ∈ (I.ideal ⟨U,u⟩)^3

namespace Marked
variable (T : Marked D u I z a E)

def ψ (T : Marked D u I z a E) := toMark T.j T.α
def φ (T : Marked D u I z a E) := coordinate T.ψ

theorem parameter [IsIntegral X] {y : X} (v : y ∈ U) (s : y ∈ I.support) :
    T.φ Polynomial.X ≠ 0 ∧ ¬ IsUnit (T.φ Polynomial.X) ∧
      I.ideal ⟨U,u⟩ = Ideal.span {T.φ Polynomial.X} :=
  marked_parameter T.α T.ends.aff T.j u I y v s T.center

theorem expansion [M.IsQuasicoherent] {n : ℕ} (h : m+1 = n) :
    OnBranches D T.P T.Q T.ψ n a E :=
  T.ends.expansion T.j T.changes h

end Marked
end

end
end EPI.FastChain.FirstRank
