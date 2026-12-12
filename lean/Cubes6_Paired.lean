import Mathlib

/-!
An obstruction for the cubed-root problem. The two pairings may depend
on the individual row and column. The extra geometric assumption is that
they commute, as happens in any tiling by rectangles of four cells.
-/
namespace Paired

private lemma dot_inv {ι : Type} [Fintype ι] (e : Equiv.Perm ι)
    (u v : ι → ℚ) (hu : ∀ i, u (e i) = u i) :
    ∑ i, u i * v (e i) = ∑ i, u i * v i := by
  refine Eq.trans ?_ (Equiv.sum_comp e (fun i => u i * v i))
  exact Finset.sum_congr rfl fun i _ => by simp only [hu]

/-- Centered row and column pair totals are orthogonal. The sum of
the four centered entries on any rectangle must therefore vanish. -/
private lemma rect_zero {ι : Type} [Fintype ι] (p q : Equiv.Perm ι)
    (a b d : ι → ℚ) (h : ∑ i, a i * b i = 0)
    (hb : ∀ i, b (q i) = b i)
    (hdp : ∀ i, d (p i) = d i)
    (hx : ∀ i, d i = a i + a (q i))
    (hy : ∀ i, d i = b i + b (p i)) :
    ∀ i, d i = 0 := by
  have ht : ∑ i, d i * b i = 0 := by
    calc
      _ = ∑ i, (a i * b i + b i * a (q i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hx]
        ring
      _ = 0 := by
        rw [Finset.sum_add_distrib, dot_inv q b a hb, h, zero_add]
        simp_rw [mul_comm (b _) (a _)]
        exact h
  have hd : ∑ i, d i ^ 2 = 0 := by
    calc
      _ = ∑ i, (d i * b i + d i * b (p i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hy]
        ring
      _ = 0 := by rw [Finset.sum_add_distrib, dot_inv p d b hdp, ht, zero_add]
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (d j))).mp hd i
    (Finset.mem_univ _)
  exact sq_eq_zero_iff.mp hi

private lemma strict_cube (x y : ℚ) : x ≠ y → 0 < (x - y) * (x^3 - y^3) := by
  intro h
  have mon : StrictMono (fun t : ℚ => t^3) := Odd.strictMono_pow (by decide : Odd 3)
  rcases lt_or_gt_of_ne h with h'|h'
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr h') (sub_neg.mpr (mon h'))
  · exact mul_pos (sub_pos.mpr h') (sub_pos.mpr (mon h'))

/-- Orthogonality to the difference from the opposite entry forces equality. -/
private lemma opposite_eq {ι : Type} [Fintype ι] (e : Equiv.Perm ι)
    (he : ∀ i, e (e i) = i) (x : ι → ℚ)
    (h : ∑ i, (x i - x (e i)) * (x i)^3 = 0) : ∀ i, x i = x (e i) := by
  let f := fun i => (x i - x (e i)) * (x i)^3
  have hh : ∑ i, (x i - x (e i)) * ((x i)^3 - (x (e i))^3) = 0 := by
    calc
      _ = ∑ i, (f i + f (e i)) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [f, he]
        ring
      _ = 0 := by
        rw [Finset.sum_add_distrib, Equiv.sum_comp e f, show ∑ i, f i = 0 from h, zero_add]
  have nonneg : ∀ i, 0 ≤ (x i - x (e i)) * ((x i)^3 - (x (e i))^3) := by
    intro i
    by_cases hx : x i = x (e i)
    · rw [hx, sub_self, zero_mul]
    · exact (strict_cube _ _ hx).le
  intro i
  by_contra hne
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nonneg j)).mp hh i
    (Finset.mem_univ _)
  exact (strict_cube _ _ hne).ne' hi

abbrev Cell := Fin 6 × Fin 6

/-- No injective rational root array with equal cubed row and column
sums can have commuting row and column pairings with constant pair
totals on each row and column of roots. -/
theorem paired_obstruction (x : Cell → ℚ) (s : ℚ)
    (row : ∀ i, ∑ j : Fin 6, (x (i,j))^3 = s)
    (col : ∀ j, ∑ i : Fin 6, (x (i,j))^3 = s)
    (p q : Equiv.Perm Cell)
    (pp : ∀ z, p (p z) = z) (qq : ∀ z, q (q z) = z)
    (comm : ∀ z, p (q z) = q (p z))
    (pr : ∀ z, (p z).1 = z.1) (qc : ∀ z, (q z).2 = z.2)
    (diff : ∀ z, p z ≠ z)
    (r c : Fin 6 → ℚ)
    (rp : ∀ z, x z + x (p z) = r z.1)
    (cq : ∀ z, x z + x (q z) = c z.2) : ¬ Function.Injective x := by
  let m := (∑ i, r i) / 6
  let a := fun z : Cell => r z.1 - m
  let b := fun z : Cell => c z.2 - m
  let d := fun z : Cell => a z + a (q z)
  have ha : ∀ z, a (p z) = a z := by intro z; simp only [a, pr]
  have hb : ∀ z, b (q z) = b z := by intro z; simp only [b, qc]
  have rc : (∑ i, r i) = ∑ j, c j := by
    have hrr : ∑ z : Cell, r z.1 = (∑ z, x z) + (∑ z, x z) := by
      simp_rw [← rp, Finset.sum_add_distrib, Equiv.sum_comp p x]
    have hcc : ∑ z : Cell, c z.2 = (∑ z, x z) + (∑ z, x z) := by
      simp_rw [← cq, Finset.sum_add_distrib, Equiv.sum_comp q x]
    rw [Fintype.sum_prod_type] at hrr
    rw [Fintype.sum_prod_type_right] at hcc
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, ← Finset.mul_sum] at hrr hcc
    linarith
  have ra : ∑ i, (r i - m) = 0 := by
    simp [m, Finset.sum_sub_distrib]
    ring
  have cb : ∑ j, (c j - m) = 0 := by
    simp [m, rc, Finset.sum_sub_distrib]
    ring
  have ortho : ∑ z, a z * b z = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [a, b, ← Finset.mul_sum, cb, mul_zero, Finset.sum_const_zero]
  have hd : ∀ z, d (p z) = d z := by
    intro z
    simp only [d, ← comm, ha]
  have dy : ∀ z, d z = b z + b (p z) := by
    intro z
    simp only [d, a, b, ← rp, ← cq, comm]
    ring
  have dz := rect_zero p q a b d ortho hb hd (fun _ => rfl) dy
  let e := q * p
  have he : ∀ z, e (e z) = z := by
    intro z
    change q (p (q (p z))) = z
    rw [comm, qq, pp]
  have det : ∀ z, x z - x (e z) = a z + b z := by
    intro z
    have h := dz z
    simp only [d, a, ← rp, comm] at h
    change x z - x (q (p z)) = r z.1 - m + (c z.2 - m)
    rw [← rp, ← cq]
    linarith
  have ar : ∑ z, a z * (x z)^3 = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [a, ← Finset.mul_sum, row, ← Finset.sum_mul, ra, zero_mul]
  have bc : ∑ z, b z * (x z)^3 = 0 := by
    rw [Fintype.sum_prod_type_right]
    simp only [b, ← Finset.mul_sum, col, ← Finset.sum_mul, cb, zero_mul]
  have w : ∑ z, (x z - x (e z)) * (x z)^3 = 0 := by
    simp only [det, add_mul, Finset.sum_add_distrib, ar, bc, zero_add]
  have opp := opposite_eq e he x w
  intro inj
  let z : Cell := (0,0)
  have fixed : z = q (p z) := inj (opp z)
  apply diff z
  exact Prod.ext (pr z) ((qc (p z)).symm.trans (congrArg Prod.snd fixed.symm))

#print axioms paired_obstruction
end Paired
