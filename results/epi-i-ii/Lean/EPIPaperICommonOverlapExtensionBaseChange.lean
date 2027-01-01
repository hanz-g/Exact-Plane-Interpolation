import EPIPaperICommonOverlapPullOnOpens

/-! I, §7.5. The prescribed short exact sequence, coordinates and cocycle pull back even along the closed fibre. -/

namespace EPI.FastChain.Overlap
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {M N : X.Modules} {U O W V : X.Opens} {ι : Type}
variable {P : X.Modules}

section
/-! I, §7.5. The two projection formulas for a pulled splitting. -/
open CategoryTheory.Limits
variable {Y : Scheme.{u}} (p : Y ⟶ X)
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

def IsoOn.ofIso (e : M ≅ N) (U : X.Opens) : IsoOn M N U :=
  ⟨fun {W} _ => ((sectionsFunctor W).mapIso e).toLinearEquiv,
    fun _ j s => Hom.naturality_apply e.hom j s⟩

def pullBoth (e : IsoOn P (M ⊞ N) U) :
    IsoOn ((Scheme.Modules.pullback p).obj P)
      (((Scheme.Modules.pullback p).obj M) ⊞ ((Scheme.Modules.pullback p).obj N)) (p ⁻¹ᵁ U) :=
  (e.pull p).trans (.ofIso ((Scheme.Modules.pullback p).mapBiprod M N) _)

theorem pullBoth_coords (e : IsoOn P (M ⊞ N) U) (h : W ≤ U) (x : Γ(P,W)) :
    let F := Scheme.Modules.pullback p
    two (F.obj M) (F.obj N) _ ((pullBoth p e).app (p.preimage_mono h) (p.pullbackSections P W x)) =
      (p.pullbackSections M W (two M N W (e.app h x)).1,
        p.pullbackSections N W (two M N W (e.app h x)).2) := by
  let F := Scheme.Modules.pullback p
  let a := F.mapBiprod M N
  let T := p ⁻¹ᵁ W
  refine (congrArg (fun z => two (F.obj M) (F.obj N) T (a.hom.app T z))
    (e.pull_apply p h x)).trans ?_
  let z := p.pullbackSections (M ⊞ N) W (e.app h x)
  exact Prod.ext
    ((congrArg (fun b => b.app T z) (show a.hom ≫ biprod.fst = F.map biprod.fst from
      biprod.lift_fst _ _)).trans (p.pullbackSections_naturality _ W _ _))
    ((congrArg (fun b => b.app T z) (show a.hom ≫ biprod.snd = F.map biprod.snd from
      biprod.lift_snd _ _)).trans (p.pullbackSections_naturality _ W _ _))
end

section
/-! I, §7.5. Both maps in the extension retain the stated splitting after any pullback. -/
open CategoryTheory.Limits
variable {Y : Scheme.{u}} (p : Y ⟶ X)
variable {i : M ⟶ P} {q : P ⟶ N} {e : IsoOn P (M ⊞ N) U}

theorem two_inl (N : X.Modules) (z : Γ(M,W)) :
    two M N W ((biprod.inl : M ⟶ M ⊞ N).app W z) = (z,0) :=
  Prod.ext (congrArg (fun f : M ⟶ M => f.app W z) (biprod.inl_fst (Y:=N)))
    (congrArg (fun f : M ⟶ N => f.app W z) biprod.inl_snd)

theorem SplitAt.pull (s : SplitAt i q e) :
    SplitAt ((Scheme.Modules.pullback p).map i) ((Scheme.Modules.pullback p).map q)
      (pullBoth p e) := by
  let F := Scheme.Modules.pullback p
  let G := pullBoth p e
  constructor
  · intro T w z
    refine MapOn.pull_ext p (G.toMap.comp (MapOn.ofHom (F.map i) _))
      (MapOn.ofHom biprod.inl _) ?_ w z
    intro W h x
    let k := p.preimage_mono h
    let y := p.pullbackSections M W x
    refine (congrArg (G.app k) (p.pullbackSections_naturality M W i x)).trans ?_
    apply (two (F.obj M) (F.obj N) (p ⁻¹ᵁ W)).injective
    refine (pullBoth_coords p e h (i.app W x)).trans ?_
    have t := (congrArg (two M N W) (s.into W h x)).trans (two_inl N x)
    refine Eq.trans ?_ (two_inl (M:=F.obj M) (F.obj N) y).symm
    exact Prod.ext (congrArg (p.pullbackSections M W) (congrArg Prod.fst t))
      ((congrArg (p.pullbackSections N W) (congrArg Prod.snd t)).trans
        (p.pullbackSections N W).map_zero)
  intro T w z
  refine MapOn.pull_ext p (MapOn.ofHom (F.map q) _) ((MapOn.ofHom biprod.snd _).comp G.toMap)
    ?_ w z
  intro W h x
  exact (p.pullbackSections_naturality P W q x).trans
    ((congrArg (p.pullbackSections N W) (s.out W h x)).trans
      (congrArg Prod.snd (pullBoth_coords p e h x)).symm)
end

section
/-! I, §7.5. Read the identical triangular transition with the pulled coefficient. -/
open CategoryTheory.Limits
variable {Y : Scheme.{u}} (p : Y ⟶ X)
variable {D : EPI.ExtRow M N} {u : MapOn N M (U ⊓ O)} (R : Realization D u)

theorem Realization.pull_change {T : Y.Opens} (h : T ≤ p ⁻¹ᵁ U) (v : T ≤ p ⁻¹ᵁ O)
    (z : Γ((Scheme.Modules.pullback p).obj D.E,T)) :
    (pullBoth p R.near).app h z =
      (triangular (u.pull p)).app (le_inf h v) ((pullBoth p R.far).app v z) := by
  let F := Scheme.Modules.pullback p
  let a := (pullBoth p R.near).toMap.narrow (p.preimage_mono inf_le_left : p ⁻¹ᵁ (U ⊓ O) ≤ p ⁻¹ᵁ U)
  let b := (pullBoth p R.far).toMap.narrow (p.preimage_mono inf_le_right : p ⁻¹ᵁ (U ⊓ O) ≤ p ⁻¹ᵁ O)
  refine MapOn.pull_ext p (U:=U ⊓ O) a ((triangular (u.pull p)).toMap.comp b) ?_
    (le_inf h v) z
  intro W k x
  let l := k.trans inf_le_left
  let r := k.trans inf_le_right
  let y := p.pullbackSections D.E W x
  let π := two (F.obj M) (F.obj N) (p ⁻¹ᵁ W)
  apply π.injective
  refine (pullBoth_coords p R.near l x).trans ?_
  refine Eq.trans ?_ (triangular_apply (u.pull p) (p.preimage_mono k)
    ((pullBoth p R.far).app (p.preimage_mono r) y)).symm
  let G := tilt ((u.pull p).app (p.preimage_mono k))
  refine Eq.trans ?_ (congrArg G (pullBoth_coords p R.far r x)).symm
  have d := (congrArg (two M N W) (R.change W l r x)).trans (triangular_apply u k _)
  have ds := congrArg Prod.snd d
  refine Prod.ext ?_ (congrArg (p.pullbackSections N W) ds)
  exact (congrArg (p.pullbackSections M W) (congrArg Prod.fst d)).trans
    (((p.pullbackSections M W).map_add _ _).trans (congrArg
      ((p.pullbackSections M W (two M N W (R.far.app r x)).1) + ·)
        (u.pull_apply p k _).symm))
end

section
/-! I, §7.5. The very same extension, including its charts, after change of base. -/
open CategoryTheory.Limits
variable {Y : Scheme.{u}} (p : Y ⟶ X)
variable {D : EPI.ExtRow M N} {u : MapOn N M (U ⊓ O)} (R : Realization D u)

theorem pull_cover (c : U ⊔ O = ⊤) : (p ⁻¹ᵁ U) ⊔ (p ⁻¹ᵁ O) = ⊤ := by
  change p ⁻¹ᵁ (U ⊔ O) = ⊤
  rw [c,p.preimage_top]

def Realization.pullRow (c : U ⊔ O = ⊤) :
    EPI.ExtRow ((Scheme.Modules.pullback p).obj M) ((Scheme.Modules.pullback p).obj N) where
  E := (Scheme.Modules.pullback p).obj D.E
  i := (Scheme.Modules.pullback p).map D.i
  p := (Scheme.Modules.pullback p).map D.p
  w := (R.inside.pull p).composite (R.outside.pull p) (pull_cover p c)
  short := (R.inside.pull p).short (R.outside.pull p) (pull_cover p c)

/-- In particular this specializes to the closed fibre. No flatness
of the base change is required for a locally split sequence. -/
def Realization.pull (c : U ⊔ O = ⊤) :
    Realization (U:=p ⁻¹ᵁ U) (O:=p ⁻¹ᵁ O) (R.pullRow p c) (u.pull p) where
  near := pullBoth p R.near
  far := pullBoth p R.far
  inside := R.inside.pull p
  outside := R.outside.pull p
  change _ := R.pull_change p
end

end
end EPI.FastChain.Overlap
