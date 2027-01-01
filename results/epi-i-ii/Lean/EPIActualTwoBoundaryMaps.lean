import EPIActualOrdinaryFirstCohomology
import EPIActualTransportedObstruction
import EPIMarkedBoundarySplitting

/-! On the specific strict transform chosen by the labelled Rees charts
we have the two H¹ spaces, the two long exact sequences on the plane
and a simultaneous linear right inverse on the same ten velocities. -/
namespace EPI.ActualNormalConnecting
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection
open EPI.Incidence EPI.Incidence.Marked EPI.Incidence.Coble EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.Transverse EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet Module
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}}

def fat (p : Ten → k × k) (d : Div) : (Plane k).IdealSheafData :=
  ∏ i, (marks p i).ker ^ ordersOf d i

def strictLine (p : Ten → k × k) (d : Div) (u : X ⟶ Plane k) : X.Modules :=
  siteTensor ((pullback u).obj (twist k d.1.toNat)) ((fat p d).comap u).sheaf

abbrev H (p : Ten → k × k) (d : Div) (u : X ⟶ Plane k) :=
  Cohomology (strictLine p d u) 1

variable {p : Ten → k × k} {f s : R k}

def Boundaries (p : Ten → k × k) (f s : R k) (u : X ⟶ Plane k) : Prop :=
  let _ : (Plane k).Over (Spec (CommRingCat.of k)) := ⟨ground k⟩
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨u ≫ ground k⟩
  ∃ (x : LocalData k →ₗ[k] H p fast u) (y : LocalData k →ₗ[k] H p slow u)
    (g : H p fast u ≃ₗ[k] Coker p fast) (h : H p slow u ≃ₗ[k] Coker p slow),
    FromBoundary p fast (fat p fast) (twist k fast.1.toNat) x ∧
    FromBoundary p slow (fat p slow) (twist k slow.1.toNat) y ∧
    (∀ z, g (x z) = obstruction p fast z) ∧
    (∀ z, h (y z) = obstruction p slow z) ∧
    SplitOnMotion p f s x y

theorem both.split {u : X ⟶ Plane k}
    (t : both (ground k) (marks p) p (twist k) u)
    (o : Function.Surjective (jointMap p f s))
    (a : finrank k (Coker p fast) = 10) (b : finrank k (Coker p slow) = 1) :
    Boundaries p f s u := by
  let _ : (Plane k).Over (Spec (CommRingCat.of k)) := ⟨ground k⟩
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨u ≫ ground k⟩
  obtain ⟨⟨r⟩,t₁⟩ := (t fast.1.toNat (ordersOf fast)).2.2
  obtain ⟨⟨l⟩,t₂⟩ := (t slow.1.toNat (ordersOf slow)).2.2
  obtain ⟨x,g,xx,gx,_⟩ := transported p fast (fat p fast) (twist k fast.1.toNat) r t₁
  obtain ⟨y,h,yy,hy,_⟩ := transported p slow (fat p slow) (twist k slow.1.toNat) l t₂
  exact ⟨x,y,g,h,xx,yy,gx,hy,split_motion o a b g h gx hy⟩

theorem simultaneous_boundary (hp : Function.Injective p)
    (o : Function.Surjective (jointMap p f s))
    (a : finrank k (Coker p fast) = 10) (b : finrank k (Coker p slow) = 1) :
    ordinary p (fun u => both (ground k) (marks p) p (twist k) u ∧ Boundaries p f s u) :=
  (one_surface k p hp).mono (fun _ h => ⟨h,h.split o a b⟩)

end
end EPI.ActualNormalConnecting
