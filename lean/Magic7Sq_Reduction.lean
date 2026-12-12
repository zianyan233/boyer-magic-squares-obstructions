import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Elementary reductions used by the two searches. These lemmas concern
integer identities and coverage. They do not certify the large C++ run.
-/
namespace Boyer

theorem normal_form (a b c d e f g h i S : ℤ)
    (r₁ : a+b+c=S) (r₂ : d+e+f=S) (r₃ : g+h+i=S)
    (c₁ : a+d+g=S) (c₂ : b+e+h=S) (_c₃ : c+f+i=S)
    (d₁ : a+e+i=S) (d₂ : c+e+g=S) :
    S = 3*e ∧ ∃ x y : ℤ,
    a=e+x ∧ b=e-x-y ∧ c=e+y ∧ d=e-x+y ∧ f=e+x-y ∧
    g=e-y ∧ h=e+x+y ∧ i=e-x := by
  refine ⟨by linarith, a-e, c-e, ?_⟩
  repeat' apply And.intro
  all_goals linarith

-- The additive grid in reading order with the center omitted.
def outer (e x y : ℤ) : ℕ → ℤ
  | 0 => e-x-y
  | 1 => e-y
  | 2 => e+x-y
  | 3 => e-x
  | 4 => e+x
  | 5 => e-x+y
  | 6 => e+y
  | _ => e+x+y

def cover (q : ℤ → Prop) (e x y : ℤ) : Prop :=
  q (e-x-y) ∧ q (e-y) ∧ q (e+x-y) ∧ q (e-x) ∧ q (e-x+y) ∧
  ((q (e+y) ∧ q (e+x)) ∨ (q (e+x+y) ∧ (q (e+y) ∨ q (e+x))))

-- Seven outer squares force a pivot after suitable changes of sign.
theorem orient (q : ℤ → Prop) (e x y : ℤ) (j : ℕ)
    (h : ∀ k : ℕ, k < 8 → k ≠ j → q (outer e x y k)) :
    cover q e x y ∨ cover q e (-x) y ∨
    cover q e x (-y) ∨ cover q e (-x) (-y) := by
  have a := h 0 (by decide)
  have b := h 1 (by decide)
  have c := h 2 (by decide)
  have d := h 3 (by decide)
  have f := h 4 (by decide)
  have g := h 5 (by decide)
  have i := h 6 (by decide)
  have l := h 7 (by decide)
  simp only [outer] at a b c d f g i l
  simp only [cover, sub_neg_eq_add, ← sub_eq_add_neg]
  by_cases h₀ : j = 0
  · exact .inr (.inr (.inr ⟨l (by omega), i (by omega), g (by omega), f (by omega),
      c (by omega), .inl ⟨b (by omega), d (by omega)⟩⟩))
  by_cases h₁ : j = 1
  · exact .inr (.inr (.inl ⟨g (by omega), i (by omega), l (by omega), d (by omega),
      a (by omega), .inr ⟨c (by omega), .inr (f (by omega))⟩⟩))
  by_cases h₂ : j = 2
  · exact .inr (.inr (.inl ⟨g (by omega), i (by omega), l (by omega), d (by omega),
      a (by omega), .inl ⟨b (by omega), f (by omega)⟩⟩))
  by_cases h₃ : j = 3
  · exact .inr (.inl ⟨c (by omega), b (by omega), a (by omega), f (by omega),
      l (by omega), .inr ⟨g (by omega), .inl (i (by omega))⟩⟩)
  by_cases h₅ : j = 5
  · exact .inr (.inl ⟨c (by omega), b (by omega), a (by omega), f (by omega),
      l (by omega), .inl ⟨i (by omega), d (by omega)⟩⟩)
  left
  refine ⟨a (by omega), b (by omega), c (by omega), d (by omega), g (by omega), ?_⟩
  by_cases h₇ : j = 7
  · exact .inl ⟨i (by omega), f (by omega)⟩
  right
  refine ⟨l (by omega), ?_⟩
  by_cases h₆ : j = 6
  · exact .inr (f (by omega))
  exact .inl (i (by omega))

-- The two progressions and the three possible remaining outer cells.
theorem decode (e x y a b d : ℤ)
    (ha : e-x-y=a^2) (hb : e-y=b^2) (hd : e-x=d^2) :
    e+x-y=2*b^2-a^2 ∧ e-x+y=2*d^2-a^2 ∧
    e+y=b^2+2*d^2-2*a^2 ∧ e+x=d^2+2*b^2-2*a^2 ∧
    e+x+y=2*b^2+2*d^2-3*a^2 := by
  repeat' apply And.intro
  all_goals linarith

theorem root_bound (e r opposite : ℤ) (h : r^2 + opposite = 2*e)
    (pos : 0 < opposite) (cap : e ≤ 10^19) :
    r < 4472135955 := by
  by_contra! hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show (0:ℤ) ≤ r+4472135955 by linarith)]

-- Four required outer squares give a rational point on E_0.
theorem outer_curve (U V d a b c f : ℤ)
    (h₁ : a^2=U-d) (h₂ : b^2=U+d)
    (h₃ : c^2=V-d) (h₄ : f^2=V+d) :
    (d*a*b*c*f)^2=d^2*(d^2-U^2)*(d^2-V^2) := by
  simp only [mul_pow, h₁, h₂, h₃, h₄]
  ring

-- X'=(X+ab)^2/X, Y'=Y(X^2-a^2 b^2)/X^2, with denominators cleared.
theorem isogeny_identity (a b X Y : ℤ)
    (h : Y^2=X*(X-a^2)*(X-b^2)) :
    (Y*(X^2-a^2*b^2))^2 =
    X*(X+a*b)^2*((X+a*b)^2-4*a*b*X)*((X+a*b)^2-(a+b)^2*X) := by
  rw [mul_pow, h]
  ring

end Boyer
