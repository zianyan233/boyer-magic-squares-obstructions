import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A strict obstruction for a particular pair of transversals of the cubic-pencil
construction. The two chosen coordinates x,y sum to the common triple sum.
The remaining coordinates in the first triple multiply to r, and in the
second they are u,v with u+v=x. We have swapped the triples if needed so x ≤ y.
All claims are over the rationals. No global nonexistence claim is made.
-/

namespace Pencil

private def cert (x w z : ℚ) : ℚ :=
  2*w^2*x + 6*w^2*z + 3*w*x^2 + 10*w*x*z + 3*w*z^2 +
    x^3 + 4*x^2*z + 2*x*z^2

private theorem cert_pos {x w z : ℚ} (hx : 0 < x) (hw : 0 ≤ w)
    (hz : 0 < z) : 0 < cert x w z := by
  unfold cert
  positivity

theorem strict_gap (x y r u v d : ℚ)
    (hx : 0 < x) (hxy : x ≤ y) (hr : 0 < r)
    (hu : 0 < u) (hv : 0 < v) (hs : u + v = x)
    (hud : 0 < u + d) (hvd : 0 < v + d)
    (hp : 0 < r + d*(y+d))
    (hbal : ((x+d)*(y+d)+r)*(y*(u*v)) =
            ((x+d)*(y+d)+u*v)*(x*r)) :
    (r+d*(y+d)) * (u*v + (x+y+d)*(y+d)) < (x+d)*(y+d)^3 := by
  let X := x + d
  let Y := y + d
  let H := 4*X*Y-x*(y-x)
  let B := x*y*X*Y
  have hz : 0 < 2*d+x := by linarith
  have hw : 0 ≤ y-x := by linarith
  have hy : 0 < y := by linarith
  have hX : 0 < X := by unfold X; linarith
  have hY : 0 < Y := by unfold Y; linarith
  have hH : 0 < H := by
    have he : H = x^2 + 2*x*(2*d+x) + (2*d+x)^2 + (y-x)*(x+2*(2*d+x)) := by
      unfold H X Y
      ring
    rw [he]
    positivity
  have ham : u*v ≤ x^2/4 := by
    rw [← hs]
    nlinarith [sq_nonneg (u-v)]
  have hk : 0 < y*X*Y+(y-x)*r := by positivity
  have hbound : H*r ≤ B := by
    apply le_of_mul_le_mul_left _ hx
    have h := mul_le_mul_of_nonneg_right ham hk.le
    unfold H B X Y
    unfold X Y at h
    linear_combination 4 * h - 4 * hbal
  have hE : 0 < x^2/4+(x+y+d)*Y := by
    have he : 0 < x+y+d := by unfold Y at hY; linarith
    positivity
  have hp' : 0 < H * (r + d*Y) := mul_pos hH hp
  have hC : 0 < x*Y^2*cert x (y-x) (2*d+x)/4 := by
    have hc := cert_pos hx hw hz
    positivity
  have hid :
      H*(X*Y^3) - (B + H*d*Y)*(x^2/4+(x+y+d)*Y)
      = x*Y^2*cert x (y-x) (2*d+x)/4 := by
    unfold H B X Y cert
    ring
  change (r+d*Y)*(u*v+(x+y+d)*Y) < X*Y^3
  apply lt_of_mul_lt_mul_left _ hH.le
  rw [← mul_assoc]
  calc
    _ ≤ H*(r+d*Y)*(x^2/4+(x+y+d)*Y) :=
      mul_le_mul_of_nonneg_left (add_le_add_left ham _) hp'.le
    _ ≤ (B + H*d*Y)*(x^2/4+(x+y+d)*Y) := by
      apply mul_le_mul_of_nonneg_right _ hE.le
      linear_combination hbound
    _ < H*(X*Y^3) := sub_pos.mp (hid.symm ▸ hC : 0 < H*(X*Y^3) -
      (B+H*d*Y)*(x^2/4+(x+y+d)*Y))

end Pencil

/-- The quadratic from the second 12-label layout has no nondegenerate real
    point. Only the final step of the algebraic elimination is formalized. -/
theorem pair_layout_collapse (a b c j k : ℚ)
    (hb : b + k = 0)
    (h : 3*c^2 - 2*c*j + 3*j^2 + 2*k^2 = 0) :
    a+b+c = a-b-c := by
  have hc : c = 0 := by
    nlinarith [sq_nonneg (c-j), sq_nonneg j, sq_nonneg k]
  have hk : k = 0 := by
    nlinarith [sq_nonneg (c-j), sq_nonneg j, sq_nonneg c]
  linarith
