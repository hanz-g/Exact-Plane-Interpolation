import EPI.SeamCurveFieldResult
namespace EPI.Incidence.Coble.CenterProjection
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
universe u
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.SmoothFiber EPI.Incidence.Coble.NormalBase
open EPI.Incidence.Coble.ParameterOpen EPI.Incidence.Coble.CommonOpen
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.ProjCoordinates
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.MixedInverse
open EPI.Incidence.Coble.ReesChange MvPolynomial
variable {K : Type u} [Field K] {v : Ten → K × K} {a : Div}
variable {f : Bin K} {n : ℕ} {e : FieldOfDefinition →+* K} {F : H 3 K}
variable {v₀ : Ten → Geometric K × Geometric K} {q s : Bin (Geometric K)}
variable {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {W : Ten → Fin 2 → PowerSeries K} {P : Fin 2 → Geometric K}
variable {A : Type u} [CommRing A] [Algebra K A]
variable {b c : PatchIndex} {r : Resolution V} {Q Q' : Quartics (Marked.point e)}
def patchAt : PatchIndex → Patch
  | .plain i => i
  | .over _ _ => .front

def chartMap (e : FieldOfDefinition →+* K) : PatchIndex → Bin K →ₐ[K] Bin K
  | .plain _ => AlgHom.id _ _
  | .over j i =>
    { ReesChange.radial (specialList e j) i with
      commutes' := fun x => ReesChange.radial_C (specialList e j) i x }

theorem coordinate (e : FieldOfDefinition →+* K) (b : PatchIndex) (j : Fin 3) :
    chartMap e b (ProjCoordinates.coords K (axis (patchAt b)) j) = anchor e b j := by
  rw [MovingForm.same_coords]
  cases b with
  | plain i => rfl
  | «over» k i =>
    have t : ∀ x, chartMap e (.over k i) x = ReesChange.radial (specialList e k) i x :=
      fun _ => rfl
    rw [t]
    fin_cases j <;> simp [PlaneOverlap.coordinate,vector,patchAt,MixedInverse.anchor,ReesChange.radial_X,
      specialList,PlaneBlowup.ray]

def planeMap (e : FieldOfDefinition →+* K) (b : PatchIndex) :
    SpecOf (Bin K) ⟶ ProjectiveMarks.Plane K :=
  LineScheme.pull (chartMap e b) ≫ inclusion K (axis (patchAt b))

theorem base (e : FieldOfDefinition →+* K) (b : PatchIndex) :
    planeMap e b ≫ ProjectiveMarks.base K = LineScheme.structureMap K (Bin K) := by
  rw [planeMap,Category.assoc,ProjectiveMarks.base,inclusion_base]
  exact LineScheme.over_field (chartMap e b)
theorem to_plane (φ ψ : Bin K →ₐ[K] A) (h : Agrees (pointOf e b φ) (pointOf e c ψ)) :
    LineScheme.pull φ ≫ planeMap e b = LineScheme.pull ψ ≫ planeMap e c := by
  rw [planeMap,planeMap,← Category.assoc,← Category.assoc,← LineScheme.pull_comp,
    ← LineScheme.pull_comp]
  apply (ProjCoordinates.proportional (axis (patchAt b)) (φ.comp (chartMap e b))
    (axis (patchAt c)) (ψ.comp (chartMap e c))).mpr
  obtain ⟨u,a,v⟩ := h.symm.base
  refine ⟨a.unit,fun j => ?_⟩
  rw [AlgHom.comp_apply,AlgHom.comp_apply,coordinate,coordinate]
  exact congrFun v j

def chartPlane (Q : Quartics (Marked.point e)) (j : LineScheme.Label V) :
    Sheet (LineScheme.algebra Q j) ⟶ ProjectiveMarks.Plane K :=
  LineScheme.pull (ParameterOpen.project _) ≫ planeMap e j.2.val.index

theorem chart_ground (Q : Quartics (Marked.point e)) (j : LineScheme.Label V) :
    chartPlane Q j ≫ ProjectiveMarks.base K =
      LineScheme.structureMap K (ParameterOpen.Surface (LineScheme.algebra Q j)) := by
  rw [chartPlane,Category.assoc,base,LineScheme.over_field]

theorem front (Q : Quartics (Marked.point e)) (j : LineScheme.Label V)
    (t : j.2.val.index = .plain .front) :
    chartPlane Q j = LineScheme.pull (ParameterOpen.project (LineScheme.algebra Q j)) ≫
      ProjectiveMarks.front K := by
  rw [chartPlane,t,planeMap,chartMap,LineScheme.pull_id,Category.id_comp]
  rfl
variable {j k : LineScheme.Label V}

theorem lower_base (Q : Quartics (Marked.point e)) (j : LineScheme.Label V) :
    LineScheme.localMap Q j ≫ LineScheme.base K =
      LineScheme.structureMap K (ParameterOpen.Surface (LineScheme.algebra Q j)) :=
  LineScheme.piece_structure _ _ _

theorem affine_agree [CharZero K] [IsAlgClosed K]
    (φ : ParameterOpen.Surface (LineScheme.algebra Q j) →ₐ[K] A)
    (ψ : ParameterOpen.Surface (LineScheme.algebra Q' k) →ₐ[K] A)
    (h : LineScheme.pull φ ≫ LineScheme.localMap Q j = LineScheme.pull ψ ≫ LineScheme.localMap Q' k) :
    LineScheme.pull φ ≫ chartPlane Q j = LineScheme.pull ψ ≫ chartPlane Q' k := by
  have a := (LineScheme.compare (U:=j.2.val) (W:=k.2.val) (Q:=Q) (Q':=Q')
    (i:=j.1) (k:=k.1) φ ψ).mp h
  rw [chartPlane,chartPlane,← Category.assoc,← Category.assoc,
    ← LineScheme.pull_comp,← LineScheme.pull_comp]
  exact to_plane _ _ a
variable [CharZero K] [IsAlgClosed K]

theorem from_spec (R : CommRingCat.{u})
    (a : Spec R ⟶ Sheet (LineScheme.algebra Q j))
    (b : Spec R ⟶ Sheet (LineScheme.algebra Q' k))
    (h : a ≫ LineScheme.localMap Q j = b ≫ LineScheme.localMap Q' k) :
    a ≫ chartPlane Q j = b ≫ chartPlane Q' k := by
  obtain ⟨m,u⟩ := Spec.map_surjective (a ≫ LineScheme.localMap Q j ≫ LineScheme.base K)
  let := m.hom.toAlgebra
  have l : a ≫ LineScheme.structureMap K (ParameterOpen.Surface (LineScheme.algebra Q j)) =
      LineScheme.structureMap K R := by rw [← lower_base];exact u.symm
  have r : b ≫ LineScheme.structureMap K (ParameterOpen.Surface (LineScheme.algebra Q' k)) =
      LineScheme.structureMap K R := by
    rw [← lower_base,← Category.assoc,← h,Category.assoc]
    exact u.symm
  obtain ⟨φ,q,_⟩ := LineScheme.over_bijective a l
  obtain ⟨ψ,w,_⟩ := LineScheme.over_bijective b r
  rw [← q,← w] at h ⊢
  exact affine_agree φ ψ h

set_option backward.isDefEq.respectTransparency false in
theorem agree {T : Scheme.{u}}
    (a : T ⟶ Sheet (LineScheme.algebra Q j)) (b : T ⟶ Sheet (LineScheme.algebra Q' k))
    (h : a ≫ LineScheme.localMap Q j = b ≫ LineScheme.localMap Q' k) :
    a ≫ chartPlane Q j = b ≫ chartPlane Q' k := by
  apply Scheme.Cover.hom_ext T.affineCover
  intro z
  rw [← Category.assoc,← Category.assoc]
  apply from_spec _
  rw [Category.assoc,Category.assoc,h]
theorem spread {p : LineScheme.line K ⟶ ProjectiveMarks.Plane K}
    (l : p ≫ ProjectiveMarks.base K = LineScheme.base K)
    (q : LineScheme.localMap Q j ≫ p = chartPlane Q j)
    (a : Nonempty (Sheet (LineScheme.algebra Q j)).carrier)
    (Q' : Quartics (Marked.point e)) (k : LineScheme.Label V) :
    LineScheme.localMap Q' k ≫ p = chartPlane Q' k := by
  have := LineScheme.integral K
  have := plane_proper K
  have := isReduced_of_isOpenImmersion (LineScheme.localMap Q' k)
  have : IsDominant (LineScheme.localMap Q j) := by infer_instance
  have := IsDominant.pullback_fst_of_isOpenMap (LineScheme.localMap Q' k)
    (LineScheme.localMap Q j) (LineScheme.localMap Q' k).isOpenEmbedding.isOpenMap
  apply ext_of_isDominant_of_isSeparated (ProjectiveMarks.base K) _
    (pullback.fst (LineScheme.localMap Q' k) (LineScheme.localMap Q j))
  · rw [← Category.assoc,pullback.condition,Category.assoc,q]
    exact agree _ _ pullback.condition.symm
  rw [Category.assoc,l,lower_base,chart_ground]

end
end EPI.Incidence.Coble.CenterProjection
