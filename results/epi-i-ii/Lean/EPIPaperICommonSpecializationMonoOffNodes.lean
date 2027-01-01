import EPIPaperICommonApplicationOneSmoothFamily
import EPIPaperICommonNodeTotalFrame

/-! I, §7.5. To prove a morphism of coherent sheaves is monic, it suffices to check injectivity away from a finite set of closed points and depth at least one there on the source alone. -/

namespace EPI.FastChain.Specialization
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwistedNode
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {M N : X.Modules} {U V : X.Opens} {x : X}

section
/-! Test injectivity of a map of sheaves on germs. On an arbitrary open it suffices to know the stalk maps there. -/
theorem sections_agree {t r : Γ(M,U)}
    (e : ∀ x, ∀ h : x ∈ U, M.presheaf.germ U x h t = M.presheaf.germ U x h r) :
    t = r := by
  apply TopCat.Presheaf.IsSheaf.section_ext M.isSheaf
  intro x h
  obtain ⟨W,u,i,j,a⟩ := M.presheaf.germ_eq x h h t r (e x h)
  refine ⟨W,i.le,u,?_⟩
  rwa [Subsingleton.elim i (homOfLE i.le),Subsingleton.elim j (homOfLE i.le)] at a

theorem section_injective (φ : M ⟶ N) (a : ∀ y ∈ U, Function.Injective (φ.stalkₗ y)) :
    Function.Injective (φ.app U) := by
  intro t r e
  apply sections_agree
  intro y h
  apply a y h
  rw [Hom.stalkₗ_germ,Hom.stalkₗ_germ,e]

theorem mono_at_stalks (φ : M ⟶ N) (a : ∀ y, Function.Injective (φ.stalkₗ y)) :
    Mono φ := by
  constructor
  intro Q f g e
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro s
  apply section_injective φ (U:=U) (fun y _ => a y)
  exact congrArg (fun t : Q ⟶ N => t.app U s) e
end

section
/-! An injective restriction to a principal open and one regular scalar on the source stalk suffice to detect equality at the missing point. -/
theorem cancel_power {R A : Type*} [Monoid R] [MulAction R A] {a : R}
    (h : Function.Injective (fun u : A => a • u)) (n : ℕ) :
    Function.Injective (fun u : A => a^n • u) := by
  induction n with
  | zero =>
    intro u v e
    simpa only [pow_zero,one_smul] using e
  | succ n ih =>
    intro u v e
    apply ih
    apply h
    simpa only [pow_succ',mul_smul] using e

theorem agree_after_power [M.IsQuasicoherent] (h : IsAffineOpen U)
    (a : Γ(X,U)) {s t : Γ(M,U)} (p : M.basicOpenRestrict a s = M.basicOpenRestrict a t) :
    ∃ n : ℕ, a^n • s = a^n • t := by
  have := M.isLocalizedModule_basicOpenRestrict h a
  obtain ⟨⟨c,n,rfl⟩,w⟩ := (IsLocalizedModule.eq_iff_exists (.powers a) (M.basicOpenRestrict a)).mp p
  exact ⟨n,w⟩

theorem punctured_germ [M.IsQuasicoherent] (φ : M ⟶ N)
    (k : IsAffineOpen U) (v : x ∈ U) (a : Γ(X,U))
    (j : Function.Injective (fun m : M.presheaf.stalk x => X.presheaf.germ U x v a • m))
    (p : ∀ y ∈ X.basicOpen a, Function.Injective (φ.stalkₗ y))
    {s t : Γ(M,U)} (e : φ.app U s = φ.app U t) :
    M.presheaf.germ U x v s = M.presheaf.germ U x v t := by
  let r : X.basicOpen a ⟶ U := homOfLE (X.basicOpen_le a)
  have f : M.basicOpenRestrict a s = M.basicOpenRestrict a t := by
    apply section_injective φ p
    change φ.app _ (M.presheaf.map r.op s) = φ.app _ (M.presheaf.map r.op t)
    rw [Hom.naturality_apply,Hom.naturality_apply,e]
  obtain ⟨n,w⟩ := agree_after_power k a f
  have g := congrArg (M.presheaf.germ U x v) w
  rw [M.germ_smul,M.germ_smul,map_pow] at g
  exact cancel_power j n g
end

section
/-! A morphism of a quasicoherent sheaf is mono if every missing stalk admits a source-regular local function whose principal open is already covered by injectivity. -/
def DetectsAt (φ : M ⟶ N) (x : X) : Prop :=
  ∃ U : X.Opens, ∃ v : x ∈ U, ∃ a : Γ(X,U),
    Function.Injective (fun m : M.presheaf.stalk x => X.presheaf.germ U x v a • m) ∧
      ∀ y ∈ X.basicOpen a, Function.Injective (φ.stalkₗ y)

theorem DetectsAt.section [M.IsQuasicoherent] {φ : M ⟶ N} (h : DetectsAt φ x)
    (v : x ∈ V) {s t : Γ(M,V)} (e : φ.app V s = φ.app V t) :
    M.presheaf.germ V x v s = M.presheaf.germ V x v t := by
  obtain ⟨U,u,a,r,p⟩ := h
  obtain ⟨W,b,y,k⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ U ⊓ V from ⟨u,v⟩)
  let i : W ⟶ U := homOfLE (k.trans inf_le_left)
  let j : W ⟶ V := homOfLE (k.trans inf_le_right)
  let w := X.presheaf.map i.op a
  have d : X.basicOpen w ≤ X.basicOpen a := by
    rw [show w = _ from rfl,X.basicOpen_res]
    exact inf_le_right
  have l : Function.Injective (fun m : M.presheaf.stalk x => X.presheaf.germ W x y w • m) := by
    dsimp only [w]
    rw [TopCat.Presheaf.germ_res_apply]
    exact r
  rw [← M.presheaf.germ_res_apply j x y s,← M.presheaf.germ_res_apply j x y t]
  apply punctured_germ φ b y w l (fun z m => p z (d m))
  rw [Hom.naturality_apply,Hom.naturality_apply,e]

theorem mono_by_punctures [M.IsQuasicoherent] (φ : M ⟶ N)
    (h : ∀ y, Function.Injective (φ.stalkₗ y) ∨ DetectsAt φ y) : Mono φ := by
  constructor
  intro Q f g e
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro s
  have a : φ.app U (f.app U s) = φ.app U (g.app U s) :=
    congrArg (fun t : Q ⟶ N => t.app U s) e
  apply sections_agree
  intro y u
  rcases h y with r|r
  · apply r
    rw [Hom.stalkₗ_germ,Hom.stalkₗ_germ,a]
  exact r.section u a
end

section
/-! A quasicoherent source with a regular nonunit at each exceptional closed point has no nonzero kernel supported on that finite set. -/
def HasRegularGerm (M : X.Modules) (x : X) : Prop :=
  ∃ a : X.presheaf.stalk x, ¬ IsUnit a ∧ Function.Injective (fun m : M.presheaf.stalk x => a • m)

theorem HasRegularGerm.detect {φ : M ⟶ N} (h : HasRegularGerm M x)
    (u : x ∈ U) (b : ∀ y ∈ U, y ≠ x → Function.Injective (φ.stalkₗ y)) :
    DetectsAt φ x := by
  obtain ⟨a,h₀,h₁⟩ := h
  obtain ⟨W,w,v,f,rfl⟩ := X.presheaf.exists_le_germ_eq a u
  refine ⟨W,v,f,h₁,?_⟩
  intro y k
  apply b y (w (X.basicOpen_le f k))
  rintro rfl
  exact h₀ ((X.mem_basicOpen _ _ v).mp k)

theorem mono_off_finite [M.IsQuasicoherent] (φ : M ⟶ N)
    {D : Set X} (d : D.Finite) (c : ∀ x ∈ D, IsClosed ({x} : Set X))
    (h : ∀ x ∈ D, HasRegularGerm M x) (p : ∀ x ∉ D, Function.Injective (φ.stalkₗ x)) :
    Mono φ := by
  apply mono_by_punctures
  intro x
  by_cases t : x ∈ D
  · right
    have z : IsClosed (D \ {x}) := by
      have k := (d.sdiff (t:={x})).isClosed_biUnion (f:=fun y => ({y} : Set X))
        (fun y w => c y w.1)
      rwa [show (⋃ y ∈ (D \ {x}), ({y} : Set X)) = D \ {x} by ext; simp] at k
    let O : X.Opens := ⟨(D \ {x})ᶜ,z.isOpen_compl⟩
    apply (h x t).detect (U:=O) (by simp [O])
    intro y a m
    exact p y (fun j => a ⟨j,m⟩)
  exact Or.inl (p x t)
end

end
end EPI.FastChain.Specialization
