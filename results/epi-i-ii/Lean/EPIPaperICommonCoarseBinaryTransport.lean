import EPIPaperICommonSymmetricTransition
import EPIPaperICommonLineCoverRestrictGeneric
import EPIPaperICommonOverlapAdaptedPairs

/-! I, §7.5. Semilinear functoriality, retractions and simultaneous rescaling in ordered binary powers. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
universe u
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
variable {R S V W : Type u} [CommRing R] [CommRing S] {d : ℕ}

section
/-! I, §7.5. The map induced on all binary coefficient vectors, including arbitrary change of scalars. -/
variable [AddCommGroup V] [Module R V] [AddCommGroup W] [Module S W]
  {φ : R →+* S}

/-- Write a semilinear map of pairs as an actual transformation of
coefficient vectors of every homogeneous degree. -/
def binary (b : Module.Basis Bool R V) (c : Module.Basis Bool S W)
    (f : V →ₛₗ[φ] W) (d : ℕ) : (Fin (d+1) → R) →ₛₗ[φ] (Fin (d+1) → S) :=
  (write c d).symm.toLinearMap.comp ((homogeneousSubmoduleMapₛₗ f d).comp (write b d).toLinearMap)

theorem write_binary (b : Module.Basis Bool R V) (c : Module.Basis Bool S W)
    (f : V →ₛₗ[φ] W) (x : Fin (d+1) → R) :
    write c d (binary b c f d x) = homogeneousSubmoduleMapₛₗ f d (write b d x) :=
  (write c d).apply_symm_apply _
end

section
/-! I, §7.5. Composition and diagonal scaling for coefficients of homogeneous powers. -/
variable [AddCommGroup V] [Module R V] [AddCommGroup W] [Module S W]
  {φ : R →+* S}
variable {A Z : Type u} [CommRing A] [AddCommGroup Z] [Module A Z]
    {ψ : S →+* A} {ρ : R →+* A} [RingHomCompTriple φ ψ ρ]

theorem binary_comp (b : Module.Basis Bool R V) (c : Module.Basis Bool S W)
    (e : Module.Basis Bool A Z) (f : V →ₛₗ[φ] W) (g : W →ₛₗ[ψ] Z)
    (x : Fin (d+1) → R) :
    binary c e g d (binary b c f d x) = binary b e (g.comp f) d x := by
  apply (write e d).injective
  rw [write_binary,write_binary,write_binary]
  apply Subtype.ext
  exact DFunLike.congr_fun (SymmetricAlgebra.mapₛₗ_comp_mapₛₗ f g (g.comp f)
    (fun _ => RingHomCompTriple.comp_apply) (fun _ => rfl)) (write b d x).val

theorem binary_diagonal (b : Module.Basis Bool R V) (c : Module.Basis Bool S W)
    (f : V →ₛₗ[φ] W) (u v : S)
    (a : f (b false) = u • c false) (z : f (b true) = v • c true)
    (x : Fin (d+1) → R) :
    binary b c f d x = fun i => (u^(d-i.val)*v^i.val)*φ (x i) := by
  apply (write c d).injective
  rw [write_binary]
  exact Overlap.transfer_diagonal f b c u v a z x
end

section
/-! I, §7.5. A left inverse on pairs remains a left inverse in every homogeneous degree. -/
variable [AddCommGroup V] [Module R V] [AddCommGroup W] [Module S W]
  {φ : R →+* S}

theorem binary_match (b : Module.Basis Bool R V) (c : Module.Basis Bool S W)
    (f : V →ₛₗ[φ] W) (h : ∀ i, f (b i) = c i) (x : Fin (d+1) → R) :
    binary b c f d x = φ ∘ x := by
  apply (write c d).injective
  rw [write_binary,LineCover.write_natural f h]

theorem binary_id (b : Module.Basis Bool R V) (x : Fin (d+1) → R) :
    binary b b LinearMap.id d x = x :=
  binary_match b b _ (fun _ => rfl) x

theorem binary_left {V' : Type u} [AddCommGroup V'] [Module R V']
    (b : Module.Basis Bool R V) (c : Module.Basis Bool R V')
    (f : V →ₗ[R] V') (g : V' →ₗ[R] V) (h : Function.LeftInverse g f) (d : ℕ) :
    Function.LeftInverse (binary c b g d) (binary b c f d) := by
  intro x
  rw [binary_comp,show g.comp f = LinearMap.id from LinearMap.ext h,binary_id]
end

section
/-! I, §7.5. A commuting square on pairs gives a commuting square on projective coefficient vectors. -/
variable [AddCommGroup V] [Module R V] [AddCommGroup W] [Module S W]
  {φ : R →+* S}

theorem binary_square (b c : Module.Basis Bool R V) (b' c' : Module.Basis Bool S W)
    (f g : V →ₛₗ[φ] W) (p : V →ₗ[R] V) (q : W →ₗ[S] W)
    (e : ∀ i, f (b i) = b' i) (t : ∀ i, g (c i) = c' i)
    (r : ∀ i, g (p (b i)) = q (b' i)) (x : Fin (d+1) → R) :
    binary b' c' q d (φ ∘ x) = φ ∘ binary b c p d x := by
  have a : g.comp p = q.comp f := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply,LinearMap.comp_apply,e,r]
  rw [← binary_match b b' f e,← binary_match c c' g t,binary_comp,binary_comp,a]

abbrev std (R : Type u) [CommRing R] : Module.Basis Bool R (Bool → R) := Pi.basisFun R Bool

def pushPair (φ : R →+* S) : (Bool → R) →ₛₗ[φ] (Bool → S) where
  toFun v := φ ∘ v
  map_add' _ _ := funext fun _ => map_add φ _ _
  map_smul' _ _ := funext fun _ => map_mul φ _ _

theorem pushPair_std (φ : R →+* S) (i : Bool) :
    pushPair φ (std R i) = std S i := by
  funext j
  change φ (std R i j) = std S i j
  simp [std,Pi.single_apply,apply_ite φ]
end

section
/-! I, §7.5. Maps on the symmetric powers of pairs are functorial over arbitrary commutative rings. -/
abbrev Two (R : Type u) [CommRing R] := (Bool → R) →ₗ[R] (Bool → R)

def ofColumns (x : Bool → Bool → R) : Two R :=
  (std R).constr R x

theorem ofColumns_std (x : Bool → Bool → R) (i : Bool) :
    ofColumns x (std R i) = x i :=
  Module.Basis.constr_basis _ _ _ _

def act (p : Two R) (d : ℕ) : (Fin (d+1) → R) →ₗ[R] (Fin (d+1) → R) :=
  binary (std R) (std R) p d

theorem act_comp (p q : Two R) (x : Fin (d+1) → R) :
    act p d (act q d x) = act (p.comp q) d x :=
  binary_comp _ _ _ q p x

theorem act_map (φ : R →+* S) (p : Two R) (q : Two S)
    (h : ∀ i j, φ (p (std R i) j) = q (std S i) j) (x : Fin (d+1) → R) :
    act q d (φ ∘ x) = φ ∘ act p d x :=
  binary_square _ _ _ _ (pushPair φ) (pushPair φ) p q (pushPair_std φ)
    (pushPair_std φ) (fun i => funext (h i)) x

theorem act_left (p q : Two R) (h : Function.LeftInverse q p) (d : ℕ) :
    Function.LeftInverse (act q d) (act p d) :=
  binary_left _ _ _ _ h d
end

section
/-! I, §7.5. Independent rescaling of the source and target pairs gives the two diagonal factors in every degree. -/
def diagonal (a b : R) : Two R :=
  ofColumns (fun i => (if i then b else a) • std R i)

def level (a b : R) (d : ℕ) (i : Fin (d+1)) : R :=
  a^(d-i.val) * b^i.val

theorem act_diagonal (a b : R) (x : Fin (d+1) → R) :
    act (diagonal a b) d x = fun j => level a b d j * x j :=
  binary_diagonal _ _ (diagonal a b) a b
    (ofColumns_std _ false) (ofColumns_std _ true) x

theorem scaled_columns (p : Two R) (a b c e : R) (x : Fin (d+1) → R) :
    act ((diagonal a b).comp (p.comp (diagonal c e))) d x =
      fun j => level a b d j * act p d (fun i => level c e d i * x i) j := by
  rw [← act_comp,← act_comp,act_diagonal,act_diagonal]
end

end
end EPI.FastChain.Coarse
