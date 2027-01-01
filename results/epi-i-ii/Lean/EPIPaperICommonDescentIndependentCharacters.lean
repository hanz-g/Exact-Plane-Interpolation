import EPIPaperICommonDescentCompleteSection

/-! I, §7.5. Multiply two section ideals to prescribe the characters independently, including either or both zero characters. -/

namespace EPI.FastChain.Descent
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open IsLocalRing EPI.Incidence.Coble.TwistedNode
universe u
variable {K : Type u} [Field K] {R Z Y : Scheme.{u}}
open Scheme.IdealSheafData Specialization
variable {i : Z ⟶ Y} {π : Y ⟶ Spec (.of (PowerSeries K))} {b : Z ⟶ Spec (.of K)}
open Plumbing

section
/-! I, §7.5. A global section through one node has unit ideal at every other point of the closed fibre. -/
variable {σ : Spec (.of (PowerSeries K)) ⟶ Y}
    {x : Z} [IsClosedImmersion i] [IsSeparated π]

theorem away_from_graph (s : σ ≫ π = 𝟙 _) (p : σ (closedPoint (PowerSeries K)) = i x)
    (t : IsPullback i b π (Completion.center K)) {z : Z} (e : z ≠ x) :
    i z ∈ σ.ker.support.compl := by
  have := σ.isClosedImmersion_of_comp_eq_id s
  change i z ∉ (σ.ker.support : Set Y)
  rw [σ.support_ker,σ.isClosedEmbedding.isClosed_range.closure_eq]
  rintro ⟨w,hw⟩
  have v : w = closedPoint (PowerSeries K) := by
    have w₀ : π (σ w) = w := congrArg (fun f => f w) s
    have w₁ : π (i z) = Completion.center K (b z) := congrArg (fun f => f z) t.w
    rw [hw,w₁,Subsingleton.elim (b z) (closedPoint K)] at w₀
    exact w₀.symm.trans (LineCover.origin_closed K)
  exact e (i.isClosedEmbedding.injective (hw.symm.trans (v ▸ p)))

theorem graph_other (s : σ ≫ π = 𝟙 _) (p : σ (closedPoint (PowerSeries K)) = i x)
    (t : IsPullback i b π (Completion.center K)) {z : Z} (e : z ≠ x) :
    completedIdeal σ.ker (i z) = ⊤ := by
  rw [completedIdeal,σ.ker.stalkIdeal_eq_top_of_notMem_support (away_from_graph s p t e),
    Ideal.map_top]
end

section
/-! I, §7.5. The character computation on the regular chart holds for the actual completed ideal of a global section. -/
variable {σ : Spec (.of (PowerSeries K)) ⟶ Y}
    {x : Z} [IsClosedImmersion i] [IsSeparated π]
variable [IsLocallyNoetherian Z] [IsLocallyNoetherian Y] [Flat π]
    {f g : Spec (.of (PowerSeries K)) ⟶ Z} {t : Completion.PairedAt x f g}
    {m j d : ℕ} {ξ : K}
    {l : Lift i π t} (s : Uniformization (localBase π (i x)) (specializeAt i t) l.u l.v m)
    (h : IsPrimitiveRoot ξ m)

/-- A section through one node with specified character and trivial ideal
at all other points of the special fibre. -/
structure Horizontal {l : Lift i π t}
    (s : Uniformization (localBase π (i x)) (specializeAt i t) l.u l.v m)
    (h : IsPrimitiveRoot ξ m) (j : ℕ) where
  σ : Spec (.of (PowerSeries K)) ⟶ Y
  base : σ ≫ π = 𝟙 _
  hits : σ (closedPoint (PowerSeries K)) = i x
  away : ∀ z : Z, z ≠ x → i z ∈ σ.ker.support.compl
  moduleIso : weight s h j ≃ₗ[formalRing (Y.presheaf.stalk (i x))] completedIdeal σ.ker (i x)
  product : ∀ v, s.φ (moduleIso v).val = graphEquation K m j * v.val

theorem horizontal (B : IsPullback i b π (Completion.center K))
    (a₀ : f ≫ b = Spec.map (CommRingCat.ofHom PowerSeries.C))
    (a₁ : g ≫ b = Spec.map (CommRingCat.ofHom PowerSeries.C))
    (a : 0 < j) (v : j < m) : Nonempty (Horizontal s h j) := by
  obtain ⟨p⟩ := l.presented a₀ a₁ B
  have c := actual_cut t a₀ B
  obtain ⟨w⟩ := graph_point s h c p l.product (Nat.add_sub_of_le v.le) a (Nat.sub_pos_of_lt v)
  obtain ⟨σ,e,u,k⟩ := section_ideal w.ρ w.base
  refine ⟨⟨σ,e,u,fun _ z => away_from_graph e u B z,
    w.coeff.trans (LinearEquiv.ofEq _ _ k.symm),?_⟩⟩
  exact w.formula
end

section
/-! I, §7.5. The trivial character is realized by the unit ideal, without a horizontal section. -/
variable {A : Type u} [CommRing A] {r : PowerSeries K →+* A}
    {f : A →+* SpecialChart K} {x y : A} {m j : ℕ} {ξ : K}
    (s : Uniformization r f x y m) (h : IsPrimitiveRoot ξ m)

def invariant : A →ₗ[A] weight s h 0 where
  toFun v := ⟨s.φ v,(mem_completeWeight _).mpr (by rw [fixed s h,pow_zero,one_smul])⟩
  map_add' v w := Subtype.ext (map_add _ _ _)
  map_smul' a v := Subtype.ext (map_mul _ _ _)

theorem invariant_bijective : Function.Bijective (invariant s h) := by
  constructor
  · exact fun _ _ e => s.inj (congrArg Subtype.val e)
  intro v
  have z := weight_eq s h v
  rw [pow_zero,one_smul] at z
  obtain ⟨a,e⟩ := (s.image h _).mpr z
  exact ⟨a,Subtype.ext e⟩

def trivialWeight : weight s h 0 ≃ₗ[A] (⊤ : Ideal A) :=
  (LinearEquiv.ofBijective _ (invariant_bijective s h)).symm.trans
    (Submodule.topEquiv (R:=A) (M:=A)).symm

theorem trivialWeight_val (v : weight s h 0) : s.φ (trivialWeight s h v).val = v.val :=
  congrArg Subtype.val ((LinearEquiv.ofBijective _ (invariant_bijective s h)).apply_symm_apply v)
end

section
/-! I, §7.5. Record the embedding in the completed ideal and preserve it on multiplying by a unit ideal near the node. -/
variable {a : Y}
    {f : formalRing (Y.presheaf.stalk a) →+* SpecialChart K}
    {x y : formalRing (Y.presheaf.stalk a)}
    {m j : ℕ} {ξ : K}
    {s : Uniformization (localBase π a) f x y m} {h : IsPrimitiveRoot ξ m}

def equationAt (K : Type u) [Field K] (m j : ℕ) : CompletedChart K :=
  if j = 0 then 1 else graphEquation K m j

/-- The completed ideal as a coarse module, with its actual embedding.
The zero character uses a unit generator. -/
structure AtNode (s : Uniformization (localBase π a) f x y m)
    (h : IsPrimitiveRoot ξ m) (j : ℕ) (I : Y.IdealSheafData) where
  e : weight s h j ≃ₗ[formalRing (Y.presheaf.stalk a)] completedIdeal I a
  formula : ∀ v, s.φ (e v).val = equationAt K m j * v.val

def unitNode (s : Uniformization (localBase π a) f x y m)
    (h : IsPrimitiveRoot ξ m) : AtNode s h 0 ⊤ :=
  let w : (⊤ : Ideal (formalRing (Y.presheaf.stalk a))) = completedIdeal ⊤ a := by
    rw [completedIdeal,stalkIdeal_top,Ideal.map_top]
  ⟨(trivialWeight s h).trans (LinearEquiv.ofEq _ _ w),fun v => by
    rw [equationAt,ite_eq_left rfl,one_mul]
    exact trivialWeight_val s h v⟩

def AtNode.extend {I J : Y.IdealSheafData} (c : AtNode s h j I)
    (e : completedIdeal I a = completedIdeal J a) : AtNode s h j J :=
  ⟨c.e.trans (LinearEquiv.ofEq _ _ e),c.formula⟩

def AtNode.multiply {I J : Y.IdealSheafData} (c : AtNode s h j I)
    (b : a ∉ J.support) : AtNode s h j (I*J) :=
  c.extend (by
    rw [completedIdeal,completedIdeal,stalkIdeal_mul,J.stalkIdeal_eq_top_of_notMem_support b,
      Ideal.mul_top])
end

section
/-! I, §7.5. A single prescribed character can be realized by an actual horizontal ideal, trivial everywhere else on the closed fibre. -/
variable {σ : Spec (.of (PowerSeries K)) ⟶ Y}
    {x : Z} [IsClosedImmersion i] [IsSeparated π]
variable [IsLocallyNoetherian Z] [IsLocallyNoetherian Y] [Flat π]
    {f g : Spec (.of (PowerSeries K)) ⟶ Z} {t : Completion.PairedAt x f g}
    {m j d : ℕ} {ξ : K}
    {l : Lift i π t} (s : Uniformization (localBase π (i x)) (specializeAt i t) l.u l.v m)
    (h : IsPrimitiveRoot ξ m)

def SectionOrUnit (π : Y ⟶ Spec (.of (PowerSeries K))) (I : Y.IdealSheafData) : Prop :=
  I = ⊤ ∨ ∃ σ : Spec (.of (PowerSeries K)) ⟶ Y, σ ≫ π = 𝟙 _ ∧ I = σ.ker

theorem prescribe (B : IsPullback i b π (Completion.center K))
    (a₀ : f ≫ b = Spec.map (CommRingCat.ofHom PowerSeries.C))
    (a₁ : g ≫ b = Spec.map (CommRingCat.ofHom PowerSeries.C)) (v : j < m) :
    ∃ I : Y.IdealSheafData, SectionOrUnit π I ∧
      Nonempty (AtNode s h j I) ∧ ∀ z : Z, z ≠ x → i z ∉ I.support := by
  by_cases a : j = 0
  · subst j
    exact ⟨⊤,Or.inl rfl,⟨unitNode s h⟩,fun _ _ => by rw [support_top];exact fun v => v⟩
  obtain ⟨w⟩ := horizontal s h B a₀ a₁ (Nat.pos_of_ne_zero a) v
  exact ⟨w.σ.ker,Or.inr ⟨w.σ,w.base,rfl⟩,⟨⟨w.moduleIso,fun t => by
    rw [equationAt,ite_eq_right a]
    exact w.product t⟩⟩,w.away⟩
end

section
/-! I, §7.5. Prescribe the two independent characters on one ideal of the proper family by multiplying disjoint horizontal ideals. -/
variable {σ : Spec (.of (PowerSeries K)) ⟶ Y}
    {x : Z} [IsClosedImmersion i] [IsSeparated π]
variable [IsLocallyNoetherian Z] [IsLocallyNoetherian Y] [Flat π]
    {f g : Spec (.of (PowerSeries K)) ⟶ Z} {t : Completion.PairedAt x f g}
    {m j d : ℕ} {ξ : K}
    {l : Lift i π t} (s : Uniformization (localBase π (i x)) (specializeAt i t) l.u l.v m)
    (h : IsPrimitiveRoot ξ m)
variable {x' : Z} {f' g' : Spec (.of (PowerSeries K)) ⟶ Z} {t' : Completion.PairedAt x' f' g'}
    {m' j' : ℕ} {ξ' : K} {l' : Lift i π t'}
    (s' : Uniformization (localBase π (i x')) (specializeAt i t') l'.u l'.v m')
    (h' : IsPrimitiveRoot ξ' m')

theorem independent (B : IsPullback i b π (Completion.center K)) (e : x ≠ x')
    (a₀ : f ≫ b = Spec.map (CommRingCat.ofHom PowerSeries.C))
    (a₁ : g ≫ b = Spec.map (CommRingCat.ofHom PowerSeries.C))
    (b₀ : f' ≫ b = Spec.map (CommRingCat.ofHom PowerSeries.C))
    (b₁ : g' ≫ b = Spec.map (CommRingCat.ofHom PowerSeries.C))
    (v : j < m) (v' : j' < m') :
    ∃ I J : Y.IdealSheafData, SectionOrUnit π I ∧ SectionOrUnit π J ∧
      Nonempty (AtNode s h j (I*J)) ∧ Nonempty (AtNode s' h' j' (I*J)) ∧
      ∀ z : Z, z ≠ x → z ≠ x' → i z ∉ (I*J).support := by
  obtain ⟨I,p,⟨u⟩,r⟩ := prescribe s h B a₀ a₁ v
  obtain ⟨J,q,⟨w⟩,t⟩ := prescribe s' h' B b₀ b₁ v'
  refine ⟨I,J,p,q,⟨u.multiply (t x e)⟩,?_,?_⟩
  · rw [mul_comm]
    exact ⟨w.multiply (r x' e.symm)⟩
  intro z f g
  rw [support_mul]
  exact fun l => l.elim (r z f) (t z g)
end

end
end EPI.FastChain.Descent
