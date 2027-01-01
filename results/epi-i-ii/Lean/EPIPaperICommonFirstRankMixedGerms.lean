import EPIPaperICommonFirstRankPrincipalOverlap

/-! I, §§7.1 and 7.5. Read regular coefficients from the two completed charts. Combined with the free frame on the complement this detects sections on any nonempty marked open. -/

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
/-! I, §7.1. Complete the actual germ of the section in the mixed-character chart. This chart also detects sections supported at the node. -/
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

/-- The same completed mixed-character chart controls restrictions
to both branches and detects sections supported at the node. -/
structure CompletedNode (K : Type u) [Field K] (M : X.Modules) (x : X) (m : ℕ) where
  e : formalRing (X.presheaf.stalk x) ≃+* SpecialChart K
  s : NodeFrame K (Fin (m+1))
  map : AdicCompletion (maximalIdeal (X.presheaf.stalk x)) (M.presheaf.stalk x)
    →ₛₗ[e.toRingHom] s.LocalSections
  inj : Function.Injective map

namespace CompletedNode
variable (c : CompletedNode K M x m)

include c in
theorem node : NodeAt M x K :=
  ⟨c.e,m+1,c.s,c.map,c.inj⟩

def germs (hx : x ∈ N) : Γ(X,N) →+* SpecialChart K :=
  (c.e.toRingHom.comp (algebraMap (X.presheaf.stalk x)
    (formalRing (X.presheaf.stalk x)))).comp (X.presheaf.germ N x hx).hom

def complete (hx : x ∈ N) : ((sectionsFunctor N).obj M) →ₛₗ[c.germs hx] c.s.LocalSections where
  toFun t := c.map (AdicCompletion.of _ _ (M.presheaf.germ N x hx t))
  map_add' t v := by
    erw [map_add,map_add,map_add]
  map_smul' a t := by
    let g := AdicCompletion.of (maximalIdeal (X.presheaf.stalk x)) (M.presheaf.stalk x)
    change c.map (g (M.presheaf.germ N x hx (a • t))) =
      c.e.toRingHom (algebraMap (X.presheaf.stalk x) (formalRing (X.presheaf.stalk x))
        (X.presheaf.germ N x hx a)) • c.map (g (M.presheaf.germ N x hx t))
    erw [M.germ_smul,← c.map.map_smulₛₗ,algebraMap_smul,g.map_smul]

end CompletedNode
end

section
/-! I, §7.1. Both regular branch functionals come from the same completed coordinate, with the actual covering index. -/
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
namespace CompletedNode
variable (c : CompletedNode K M x m)

def branch (hx : x ∈ N) (b : Fin 2) : Γ(X,N) →+* PowerSeries K :=
  (nodeBranch K b).toRingHom.comp ((nodeCover K c.s.hm).toRingHom.comp (c.germs hx))

theorem branch_eq (hx : x ∈ N) (b : Fin 2) (f : Γ(X,N)) :
    c.branch hx b f = PowerSeries.expand c.s.m c.s.hm (nodeBranch K b (c.germs hx f)) :=
  nodeCover_branch c.s.hm b _

def atEnd (hx : x ∈ N) (b : Fin 2) (i : Fin (m+1)) :
    ((sectionsFunctor N).obj M) →ₛₗ[c.branch hx b] PowerSeries K where
  toFun v := nodeBranch K b (c.complete hx v i).val
  map_add' v w := by
    rw [map_add,Pi.add_apply,Submodule.coe_add,map_add]
  map_smul' a v := by
    rw [map_smulₛₗ,Pi.smul_apply,weight_smul,map_mul]
    rfl

end CompletedNode
end

section
/-! I, §§7.1 and 7.5. A free frame on the complement of the two nodes and the two completed mixed charts detect the section on every nonempty open. -/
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

theorem framed_stalk [IsIntegral X] [M.IsQuasicoherent]
    (o : IsAffineOpen O) (A : Frame M O (Fin (m+1))) (y : O) :
    Module.IsTorsionFree (X.presheaf.stalk y) (M.presheaf.stalk y) := by
  have : Nonempty O := ⟨y⟩
  let := X.presheaf.algebra_section_stalk y
  have := o.isLocalization_stalk y
  have := M.isLocalizedModule_germₗ y o
  let : Module.Free Γ(X,O) Γ(M,O) := Module.Free.of_basis A
  exact IsLocalizedModule.isTorsionFree (M.germₗ y) (o.primeIdealOf y).asIdeal.primeCompl

theorem detect_two [IsIntegral X] [IsLocallyNoetherian X] [M.IsFinitePresentation]
    {y : X} (o : IsAffineOpen O) (A : Frame M O (Fin (m+1)))
    (outside : ∀ t : X, t ≠ x → t ≠ y → t ∈ O)
    (a : IsClosed ({x} : Set X)) (b : IsClosed ({y} : Set X))
    (c : CompletedNode K M x m) (d : CompletedNode K M y m)
    (u : Nonempty U) : DenseDetection M U := by
  apply dense_at_nodes (K:=K) (D:={x,y}) (Set.finite_singleton y |>.insert x) _ _ _ u
  · intro t h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl | rfl
    · exact a
    exact b
  · intro t h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl | rfl
    · exact c.node
    exact d.node
  intro t h
  have v := outside t (fun e => h (Or.inl e)) (fun e => h (Or.inr e))
  exact framed_stalk o A ⟨t,v⟩
end

section
/-! I, §7.1. Test the diagonal transition in the regular power-series ring after clearing negative exponents and reversing the column order if necessary. -/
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

theorem signed_series {l : ℤ} {p q : PowerSeries K}
    (h : PowerSeries.X ^ (-l).toNat * p = PowerSeries.X ^ l.toNat * q) :
    seriesIn K p = seriesIn K q * seriesIn K PowerSeries.X ^ l := by
  have v := congrArg (seriesIn K) h
  rw [map_mul,map_mul,map_pow,map_pow] at v
  have z : seriesIn K PowerSeries.X ≠ 0 :=
    fun y => PowerSeries.X_ne_zero (seriesIn_injective K (y.trans (map_zero _).symm))
  apply mul_left_cancel₀ (pow_ne_zero (-l).toNat z)
  rw [v,mul_left_comm,mul_comm _ (seriesIn K q),← zpow_natCast (seriesIn K PowerSeries.X),
    ← zpow_natCast (seriesIn K PowerSeries.X),← zpow_add₀ z]
  congr 2
  omega

def Coefficients (c : CompletedNode K M x m) (hx : x ∈ N) (b : Fin 2)
    (j : W ⟶ O) (k : W ⟶ N) (F : Frame M O (Fin (m+1))) (l : ℕ → ℤ) : Prop :=
  ∃ δ : Equiv.Perm (Fin (m+1)), ∀ r, ∃ (a : Γ(X,N)) (t : Γ(M,N)),
    c.branch hx b a ≠ 0 ∧ shrink M k t = baseMap k a • shrink M j (F r) ∧
    ∀ i, PowerSeries.X ^ (-(l i.val)).toNat * c.atEnd hx b (δ i) t =
      PowerSeries.X ^ (l i.val).toNat * (if r = i then c.branch hx b a else 0)

theorem Coefficients.transition {c : CompletedNode K M x m} {hx : x ∈ N} {b : Fin 2}
    {j : W ⟶ O} {k : W ⟶ N} {l : ℕ → ℤ}
    (h : Coefficients c hx b j k F l) :
    Transition j k F (c.branch hx b) l := by
  obtain ⟨δ,e⟩ := h
  intro i
  refine ⟨c.atEnd hx b (δ i),fun r => ?_⟩
  obtain ⟨a,t,y,z,u⟩ := e r
  refine ⟨a,t,y,z,?_⟩
  rw [signed_series (u i)]
  split <;> simp
end

end
end EPI.FastChain.FirstRank
