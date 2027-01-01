import EPI.RotationModel

/-! The numerical witnesses of Proposition 12.1 carry both actual Taylor ranks at exactly the same speed and with a single lift for each witness. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset
open EPI.Tail EPI.Tail.Middle

variable {d m : ℤ} {a b : ℕ} {z : ℚ} {L : ℝ}

theorem of_speed (h : Parameters d m a b z) (w : Speed d m a b L z) :
    ∃ u : Model d m, u.a = a ∧ u.b = b ∧ u.z = z ∧ u.r.Stable u.μ u.P u.R := by
  obtain ⟨c,k⟩ := (narrow h w).rectangle
  have q : lengths b z = c.f.q := by
    funext i
    rw [Family.q,Problem.Choice.f,c.near.family_T]
    rfl
  have g := c.interlace.2
  have f := index c h
  refine ⟨⟨a,b,z,h,c.μ,c.f.P,c.f.R,c.parity,k.rational,?_,?_⟩,rfl,rfl,rfl,k⟩
  · rw [q]
    exact g
  rw [q]
  exact f

def UniformModel (u : Model d m) :=
  Speed d m u.a u.b (scale m) u.z ∧ u.r.Stable u.μ u.P u.R

theorem of_data {A B : ℤ} (p : Data d m A B) :
    ∃ u : Model d m, (u.a:ℤ) = A ∧ (u.b:ℤ) = B ∧ UniformModel u := by
  have a := p.a_bounds.1
  have b := p.b_bounds.1
  lift A to ℕ using (by omega)
  lift B to ℕ using (by omega)
  obtain ⟨z,v,s,_,t,g,j,x,y⟩ := p.witness
  have h : Parameters d m A B z :=
    ⟨p.choice.even,by omega,by omega,v,⟨g,j⟩,⟨x,y⟩,t,p.residuals⟩
  obtain ⟨u,r,l,k,f⟩ := of_speed h s
  exact ⟨u,by rw [r],by rw [l],by rw [UniformModel]; exact ⟨by rw [r,l,k]; exact s,f⟩⟩

def Solo (d m : ℤ) := ∃ u : Model d m, ShortSpan d m u.b

def Separated (u v : Model d m) :=
  Span d m u.b ∧ Span d m v.b ∧ 2 ≤ |(u.b:ℤ)-v.b| ∧ |(u.b:ℤ)-v.b| ≤ 37

def Double (d m : ℤ) := ∃ u v : Model d m, Separated u v

theorem short (s : Strip d m) (t : 60000 ≤ m) (v : m < 200000) :
    ∃ u : Model d m, UniformModel u ∧ ShortSpan d m u.b := by
  obtain ⟨A,B,c⟩ := short_choice d v (center d m)
  have p : Data d m A B := ⟨s,t,c⟩
  obtain ⟨u,_,k,w⟩ := of_data p
  exact ⟨u,w,by rw [k]; exact p.short_span v⟩

theorem long (s : Strip d m) (v : 200000 ≤ m) :
    ∃ u w : Model d m, UniformModel u ∧ UniformModel w ∧ Separated u w := by
  obtain ⟨A,B,A',B',i,j,c⟩ := long_choice d v (center d m)
  have p : Data d m A B := ⟨s,by omega,i⟩
  have q : Data d m A' B' := ⟨s,by omega,j⟩
  obtain ⟨u,_,k,h⟩ := of_data p
  obtain ⟨w,_,y,f⟩ := of_data q
  refine ⟨u,w,h,f,?_⟩
  rw [Separated,k,y]
  refine ⟨p.span,q.span,?_,?_⟩ <;> rw [abs_eq_max_neg] <;> omega

theorem uniform (s : Strip d m) (t : 60000 ≤ m) : Solo d m ∨ Double d m := by
  rcases lt_or_ge m 200000 with g|g
  · obtain ⟨u,_,w⟩ := short s t g
    exact Or.inl ⟨u,w⟩
  obtain ⟨u,v,_,_,w⟩ := long s g
  exact Or.inr ⟨u,v,w⟩

end
end EPI.Moment.Rotation
