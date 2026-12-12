import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

namespace Boyer

def num (s x : ℕ) := x / s.gcd x

private theorem cube_mod (a : ℕ) : a^3 % 3 = a % 3 := by
  rw [Nat.pow_mod]
  have h : a % 3 < 3 := Nat.mod_lt a (by decide)
  interval_cases a % 3 <;> decide

private theorem take_gcd {s x y : ℕ} (h : s ∣ x*y) : s ∣ s.gcd x * y :=
  dvd_trans (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr h)
    (Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _))

private theorem product_bound {s x y z : ℕ} (hs : 0 < s) (h : s ∣ x*y*z) :
    s * (num s x * num s y * num s z) ≤ x*y*z := by
  have h₁ : s ∣ s.gcd x * (y*z) := take_gcd (by rwa [← Nat.mul_assoc])
  have h₂ : s ∣ s.gcd y * (s.gcd x * z) := take_gcd (by rwa [mul_left_comm])
  have h₃ : s ∣ s.gcd z * (s.gcd x * s.gcd y) := by
    apply take_gcd
    rw [show z * (s.gcd x * s.gcd y) = s.gcd y * (s.gcd x * z) by ring]
    exact h₂
  have h₄ := Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left z hs)
    (Nat.mul_pos (Nat.gcd_pos_of_pos_left x hs) (Nat.gcd_pos_of_pos_left y hs))) h₃
  refine le_trans (Nat.mul_le_mul_right _ h₄) (le_of_eq ?_)
  unfold num
  rw [show (s.gcd z * (s.gcd x * s.gcd y)) * (x / s.gcd x * (y / s.gcd y) * (z / s.gcd z)) =
      (x / s.gcd x * s.gcd x) * (y / s.gcd y * s.gcd y) * (z / s.gcd z * s.gcd z) by ring,
      Nat.div_mul_cancel (Nat.gcd_dvd_right s x), Nat.div_mul_cancel (Nat.gcd_dvd_right s y),
      Nat.div_mul_cancel (Nat.gcd_dvd_right s z)]

/-- The middle roots are a+x and a+y. One reduced numerator is small. -/
theorem small_ratio (a x y d : ℕ) (hx : 0 < x) (hy : 0 < y) (had : a ≤ d)
    (hc : a^3 + d^3 = (a+x)^3 + (a+y)^3) :
    ∃ s : ℕ, 0 < s ∧ d+s = a+x+y ∧
      125 * (min (num s x) (min (num s y) (num s (2*a+x+y))))^3 ≤ 216*d^2 := by
  let z := 2*a+x+y
  have hi : 3*x*y*z + d^3 = (a+x+y)^3 := by
    unfold z
    nlinarith only [hc]
  have hd : d < a+x+y := by
    by_contra! h
    have hp : 0 < 3*x*y*z := by unfold z; positivity
    have hh := Nat.pow_le_pow_left h 3
    omega
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hd.le
  have hs0 : 0 < s := by omega
  refine ⟨s, hs0, hs.symm, ?_⟩
  rw [hs] at hi
  have he : 3*(x*y*z) = s*(3*d^2+3*d*s+s^2) := by nlinarith only [hi]
  have h3 : 3 ∣ s := by
    have hh := congrArg (fun t : ℕ => t%3) hi
    rw [Nat.add_mod, show 3*x*y*z = 3*(x*y*z) by ring, Nat.mul_mod_right,
      cube_mod, cube_mod] at hh
    apply Nat.dvd_of_mod_eq_zero
    omega
  have hdvd : s ∣ x*y*z := by
    obtain ⟨t,ht⟩ := h3
    refine ⟨d^2+d*s+t*s, ?_⟩
    rw [ht] at he ⊢
    nlinarith only [he]
  have hsmall : 5*s ≤ 3*d := by
    have hmid : (a+d+s)^3 ≤ 4*(a^3+d^3) := by
      rw [hc, show a+d+s = (a+x)+(a+y) by omega]
      have hsq : 2*x*y ≤ x^2+y^2 := by
        rcases le_total x y with h | h
        · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
          rw [hk]; nlinarith only [Nat.zero_le (k^2)]
        · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
          rw [hk]; nlinarith only [Nat.zero_le (k^2)]
      nlinarith only [Nat.mul_le_mul_left (3*(x+y+2*a)) hsq]
    by_contra! h
    have ht : (5*a+8*d)^3 < (5*(a+d+s))^3 := Nat.pow_lt_pow_left (by omega) (by decide)
    nlinarith only [ht, hmid, Nat.mul_le_mul_left (a^2) had,
      Nat.zero_le (a^2*d), Nat.zero_le (a*d^2), Nat.zero_le (d^3)]
  let r := min (num s x) (min (num s y) (num s z))
  have hpr : s*r^3 ≤ x*y*z := by
    refine le_trans (Nat.mul_le_mul_left s ?_) (product_bound hs0 hdvd)
    rw [show r^3 = r*r*r by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (min_le_left _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
        (le_trans (min_le_right _ _) (min_le_right _ _))
  change 125*r^3 ≤ 216*d^2
  apply Nat.le_of_mul_le_mul_left _ hs0
  nlinarith only [hpr, he, Nat.mul_le_mul_left (s*d) hsmall,
    Nat.mul_le_mul_left (s*s) hsmall, Nat.zero_le (s*d^2)]
end Boyer

namespace Boyer

/-- The searched cut is conservative. -/
theorem cutoff_two_million (a x y d : ℕ) (hx : 0 < x) (hy : 0 < y)
    (had : a ≤ d) (hd : d ≤ 2000000) (hc : a^3 + d^3 = (a+x)^3 + (a+y)^3) :
    ∃ s : ℕ, 0 < s ∧ d+s = a+x+y ∧
      min (num s x) (min (num s y) (num s (2*a+x+y))) ≤ 19048 := by
  obtain ⟨s,h₁,h₂,h₃⟩ := small_ratio a x y d hx hy had hc
  refine ⟨s,h₁,h₂,?_⟩
  by_contra! h
  have h₄ := Nat.pow_le_pow_left (Nat.succ_le_of_lt h) 3
  change 19049^3 ≤ _ at h₄
  have h₅ := Nat.pow_le_pow_left hd 2
  omega

/-- Read the original square by rows as a,b,c,d,e,f,g,h,i.
    Its additive rearrangement is a,h,f / i,d,b / e,c,g. -/
theorem additive_iff (a b c d e f g h i : ℕ) :
    (∃ t : ℕ, a+b+c=t ∧ d+e+f=t ∧ g+h+i=t ∧ a+d+g=t ∧ b+e+h=t ∧ c+f+i=t)
      ↔ (a+d=h+i ∧ a+b=f+i ∧ a+c=h+e ∧ a+g=f+e) := by
  constructor
  · rintro ⟨t, h₁,h₂,h₃,h₄,h₅,h₆⟩
    omega
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨a+b+c, by omega⟩

/-- Reduction to a ternary quadratic equation via signed pair sums. -/
theorem conic_identity (x y z w m n h : ℤ)
    (h₁ : x+y=m*h) (h₂ : z+w= -(n*h))
    (hc : x^3+y^3+z^3+w^3=0) (hn : h ≠ 0) :
    3*n*(z-w)^2 - 3*m*(x-y)^2 = (m^3-n^3)*h^2 := by
  apply mul_left_cancel₀ hn
  have h₃ : (x+y)*((x+y)^2+3*(x-y)^2)+(z+w)*((z+w)^2+3*(z-w)^2)=0 := by
    linear_combination 4 * hc
  rw [h₁,h₂] at h₃
  linear_combination -h₃

/-- A row with at least two marked rectangles and a nonempty second row
    would complete a three-edge path after closure. -/
theorem marker_bound (p q r : ℕ) (hp : p ≤ 3) (hq : q ≤ 3) (hr : r ≤ 3)
    (hpq : p = 0 ∨ q = 0 ∨ p+q ≤ 2) (hpr : p = 0 ∨ r = 0 ∨ p+r ≤ 2)
    (hqr : q = 0 ∨ r = 0 ∨ q+r ≤ 2) : p+q+r ≤ 3 := by
  omega

end Boyer

#print axioms Boyer.small_ratio
#print axioms Boyer.cutoff_two_million
#print axioms Boyer.additive_iff
#print axioms Boyer.conic_identity
#print axioms Boyer.marker_bound
