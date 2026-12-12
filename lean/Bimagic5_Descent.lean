import Mathlib.NumberTheory.FLT.Four
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/- A self-contained descent for the elliptic obstruction. -/
namespace Boyer
def F (m n : ℤ) := 3*m*n*(m+n)*(m-n)
def Good (m n : ℤ) : Prop := 0 < n ∧ n < m ∧ IsSquare (F m n)

lemma cancel_sq {x k : ℤ} (hk : k ≠ 0) (h : IsSquare (k^2*x)) : IsSquare x := by
  obtain ⟨z,hz⟩ := h
  apply Rat.isSquare_intCast_iff.mp
  use (z:ℚ)/k
  have he := congrArg (Int.cast : ℤ → ℚ) hz
  push_cast at he
  have hq : (k:ℚ) ≠ 0 := by exact_mod_cast hk
  field_simp
  linear_combination he

lemma factor_sq {a b : ℤ} (ha : 0 < a) (hc : IsCoprime a b)
    (h : IsSquare (3*a*b)) (h3 : a%3 ≠ 0) : ∃ i : ℤ, a = i^2 := by
  have hcp : IsCoprime a 3 := by
    rcases (show a%3=1 ∨ a%3=2 by omega) with h|h
    · exact ⟨1,-(a/3), by omega⟩
    · exact ⟨-1,a/3+1, by omega⟩
  obtain ⟨z,hz⟩ := h
  have hx : a*(3*b) = z^2 := by linear_combination hz
  obtain ⟨i,hi⟩ := Int.sq_of_gcd_eq_one
    (Int.isCoprime_iff_gcd_eq_one.mp (hcp.mul_right hc)) hx
  exact ⟨i, hi.resolve_right (by nlinarith [sq_nonneg i])⟩

lemma residue {a b : ℤ} (ha : 0 < a) (hc : IsCoprime a b)
    (h : IsSquare (3*a*b)) : a%3 ≠ 2 := by
  intro hh
  obtain ⟨i,rfl⟩ := factor_sq ha hc h (by omega)
  rw [sq,Int.mul_emod] at hh
  rcases (show i%3=0 ∨ i%3=1 ∨ i%3=2 by omega) with hi|hi|hi <;>
    rw [hi] at hh <;> norm_num at hh

lemma force {m n : ℤ} (h : Good m n) (co : IsCoprime m n) (odd : (m+n)%2=1) :
    ∃ a c d : ℤ, m=a^2 ∧ m+n=c^2 ∧ m-n=d^2 ∧ IsSquare (3*n) := by
  obtain ⟨hn,hm,hs⟩ := h
  have ca : IsCoprime m (m+n) := by simpa using co.mul_add_left_right 1
  have cb : IsCoprime n (m+n) := by simpa using co.symm.add_mul_left_right 1
  have cc : IsCoprime m (m-n) := by
    simpa using (IsCoprime.mul_sub_left_right_iff (z:=(1:ℤ))).mpr co
  have cd : IsCoprime n (m-n) := by
    simpa using (IsCoprime.sub_mul_left_right_iff (z:=(1:ℤ))).mpr co.symm
  have ce : IsCoprime (m+n) (m-n) := by
    have h2 : IsCoprime (m+n) 2 := ⟨1,-((m+n)/2), by omega⟩
    have h1 := h2.mul_right cb.symm
    rw [show m-n = (m+n)*1 - 2*n by ring]
    exact IsCoprime.mul_sub_left_right_iff.mpr h1
  have u := co.mul_right (ca.mul_right cc)
  have v := co.symm.mul_right (cb.mul_right cd)
  have w := ca.symm.mul_right (cb.symm.mul_right ce)
  have y := cc.symm.mul_right (cd.symm.mul_right ce.symm)
  have hu : IsSquare (3*m*(n*((m+n)*(m-n)))) := by convert hs using 1; unfold F; ring
  have hv : IsSquare (3*n*(m*((m+n)*(m-n)))) := by convert hs using 1; unfold F; ring
  have hw : IsSquare (3*(m+n)*(m*(n*(m-n)))) := by convert hs using 1; unfold F; ring
  have hy : IsSquare (3*(m-n)*(m*(n*(m+n)))) := by convert hs using 1; unfold F; ring
  have nz : m%3 ≠ 0 ∨ n%3 ≠ 0 := by
    by_contra! h0
    obtain ⟨x,y,hxy⟩ := co
    have hd : (3:ℤ) ∣ 1 := hxy ▸ dvd_add (dvd_mul_of_dvd_right
      (Int.dvd_of_emod_eq_zero h0.1) x) (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero h0.2) y)
    norm_num at hd
  have eu := residue (by omega) u hu
  have ev := residue hn v hv
  have ew := residue (by omega) w hw
  have ey := residue (by omega) y hy
  obtain ⟨a,ha⟩ := factor_sq (by omega) u hu (by omega)
  obtain ⟨c,hc⟩ := factor_sq (by omega) w hw (by omega)
  obtain ⟨d,hd⟩ := factor_sq (by omega) y hy (by omega)
  refine ⟨a,c,d,ha,hc,hd,cancel_sq (k:=a*c*d) ?_ ?_⟩
  · exact mul_ne_zero (mul_ne_zero (by intro e; rw [e] at ha; norm_num at ha; omega)
      (by intro e; rw [e] at hc; norm_num at hc; omega))
      (by intro e; rw [e] at hd; norm_num at hd; omega)
  · rw [mul_pow,mul_pow,← ha,← hc,← hd]
    convert hs using 1; unfold F; ring

lemma arrange {u v : ℤ} (hp : 0 < F u v) (hs : IsSquare (F u v)) :
    ∃ m n, Good m n ∧ m^2 ≤ u^2+v^2 := by
  have h : F |u| |v| = F u v ∨ F |v| |u| = F u v := by
    unfold F
    rcases le_total 0 u with hu|hu <;> rcases le_total 0 v with hv|hv
    · left; rw [abs_of_nonneg hu,abs_of_nonneg hv]
    · right; rw [abs_of_nonneg hu,abs_of_nonpos hv]; ring
    · right; rw [abs_of_nonpos hu,abs_of_nonneg hv]; ring
    · left; rw [abs_of_nonpos hu,abs_of_nonpos hv]; ring
  have aux : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → F x y = F u v → Good x y := by
    intro x y hx hy he
    rw [← he] at hp hs
    refine ⟨?_,?_,hs⟩
    · by_contra! h
      rw [show y=0 by omega] at hp
      simp [F] at hp
    · by_contra! h
      exact (not_le.mpr hp) (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega))
  rcases h with h|h
  · exact ⟨_,_,aux _ _ (abs_nonneg _) (abs_nonneg _) h, by rw [sq_abs]; nlinarith⟩
  · exact ⟨_,_,aux _ _ (abs_nonneg _) (abs_nonneg _) h, by rw [sq_abs]; nlinarith⟩

lemma descent {m n : ℤ} (h : Good m n) (co : IsCoprime m n) (odd : (m+n)%2=1) :
    ∃ u v, Good u v ∧ u < m := by
  obtain ⟨a,c,d,ha,hc,hd,hn3⟩ := force h co odd
  obtain ⟨hn,hm,_⟩ := h
  have ht : PythagoreanTriple (c+d) (c-d) (2*a) := by
    unfold PythagoreanTriple
    linear_combination -2*hc - 2*hd + 4*ha
  obtain ⟨k,u,v,hxy,hz⟩ := PythagoreanTriple.classification.mp ht
  have he : k^2 * F u v = 3*n := by
    have hh : (c+d)*(c-d)=2*n := by linear_combination hd - hc
    rcases hxy with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2] at hh <;>
      unfold F <;> linarith only [hh]
  have hk : k ≠ 0 := by intro hk; rw [hk] at he; norm_num at he; omega
  have hf : 0 < F u v := pos_of_mul_pos_right (by rw [he]; omega) (sq_nonneg k)
  obtain ⟨x,y,good,hb⟩ := arrange hf (cancel_sq hk (by rwa [he]))
  have hw : u^2+v^2 ≤ m := by
    have h1 : |2*a| = |k| *(u^2+v^2) := by
      rcases hz with hz|hz <;> rw [hz,abs_mul,abs_of_nonneg (show 0 ≤ u^2+v^2 by positivity)]
      all_goals simp
    have h2 : (1:ℤ) ≤ |k| := by have := abs_pos.mpr hk; omega
    have h3 : |2*a| ≤ m := by
      have h4 : a ≤ -2 ∨ 2 ≤ a := by
        by_contra! hx
        have : a=-1 ∨ a=0 ∨ a=1 := by omega
        rcases this with hh|hh|hh <;> rw [hh] at ha <;> norm_num at ha <;> omega
      apply abs_le.mpr
      rcases h4 with hh|hh <;> constructor <;> nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ u^2+v^2 by positivity)]
  exact ⟨x,y,good,by nlinarith [show 2 ≤ m by omega]⟩

lemma impossible {m n : ℤ} (h : Good m n) : False := by
  classical
  let P (k : ℕ) := ∃ x y, Good x y ∧ x.toNat = k
  have hex : ∃ k, P k := ⟨_,m,n,h,rfl⟩
  obtain ⟨x,y,hg,hh⟩ := Nat.find_spec hex
  have small : ∀ i j, Good i j → i < x → False := by
    intro i j hij hlt
    have hx := Nat.find_min' hex (show P i.toNat from ⟨i,j,hij,rfl⟩)
    have := hg.1
    have := hg.2.1
    omega
  obtain ⟨hy,hx,hs⟩ := hg
  have co : IsCoprime x y := by
    by_contra hco
    obtain ⟨p,hp,hpx,hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp
        (mt Int.isCoprime_iff_nat_coprime.mpr hco)
    obtain ⟨i,hi⟩ := Int.natCast_dvd.mpr hpx
    obtain ⟨j,hj⟩ := Int.natCast_dvd.mpr hpy
    have hp' : (1:ℤ) < p := by exact_mod_cast hp.one_lt
    have hj' : 0 < j := pos_of_mul_pos_right (hj ▸ hy) (by omega : (0:ℤ) ≤ p)
    have hi' : j < i := by nlinarith
    apply small i j ⟨hj',hi',cancel_sq (k:=(p:ℤ)^2) (by positivity) ?_⟩ (by nlinarith)
    rw [hi,hj] at hs
    convert hs using 1
    unfold F; ring
  have odd : (x+y)%2 = 1 := by
    by_contra hh'
    let i := (x+y)/2
    let j := (x-y)/2
    have hi : x = i+j := by unfold i j; omega
    have hj : y = i-j := by unfold i j; omega
    apply small i j ⟨by omega,by omega,cancel_sq (k:=2) (by norm_num) ?_⟩ (by omega)
    rw [hi,hj] at hs
    convert hs using 1; unfold F; ring
  obtain ⟨u,v,hu,hv⟩ := descent (m:=x) (n:=y) ⟨hy,hx,hs⟩ co odd
  exact small u v hu hv

theorem no_three (x y : ℚ) (hy : y ≠ 0) (he : x^3-x=3*y^2) : False := by
  let m := x.num
  let n : ℤ := x.den
  have hn : (n:ℚ) ≠ 0 := by unfold n; exact_mod_cast x.den_ne_zero
  have hx : (m:ℚ)=x*n := by
    apply (div_eq_iff hn).mp
    simpa [m,n] using x.num_div_den
  have hf : (F m n:ℚ) = (3*y*n^2)^2 := by
    unfold F; push_cast
    rw [hx]
    linear_combination 3*(n:ℚ)^4 * he
  have hp : 0 < F m n := by
    have : (0:ℚ)<F m n := by rw [hf]; positivity
    exact_mod_cast this
  have hs : IsSquare (F m n) := Rat.isSquare_intCast_iff.mp ⟨3*y*n^2,by rw [hf,sq]⟩
  obtain ⟨_,_,hg,_⟩ := arrange hp hs
  exact impossible hg
end Boyer
#print axioms Boyer.no_three

namespace Boyer
set_option maxHeartbeats 1200000
lemma final_step (m t u s : ℚ) (ht : t ≠ 0) (hs : s ≠ 0) (hr : s^2=m^2-t^2)
    (hd : 2*(3*u+4*t)*m^2+t*(3*u^2+8*u*t+8*t^2)=0) : False := by
  have hn : 3*u+4*t ≠ 0 := by
    intro h
    have : 8*t^3 = 0 := by linear_combination 3*hd - (6*m^2 + (3*u+4*t)*t)*h
    exact (by positivity : (8:ℚ)*t^3 ≠ 0) this
  apply no_three (-(3*u+6*t)/(2*t)) ((3*u+4*t)*s/(2*t^2)) (by positivity)
  field_simp
  rw [hr]
  linear_combination -3*(4*t+3*u)*hd

lemma obstruction (m n t u v p q o : ℚ) (ht : t ≠ 0) (ho : o ≠ 0)
    (h0 : v^2=u^2+4) (h1 : m^2+n^2=1-t^2-u*t) (h2 : 2*m*n= -v*t)
    (h3 : p^2+q^2=o^2)
    (hK : p*((3-2*t^2)*u+8*t)=q*(2*(-2*m+t*(u*m-v*n))))
    (hL : p*(-2*m*t)=q*(2*m^2+u*t)) : False := by
  let K := (3-2*t^2)*u+8*t
  let J := 2*(-2*m+t*(u*m-v*n))
  let L := -2*m*t
  let H := 2*m^2+u*t
  change p*K=q*J at hK
  change p*L=q*H at hL
  have det : K*H-J*L=0 := by
    apply (mul_left_cancel₀ (pow_ne_zero 2 ho))
    linear_combination (p*H+q*L)*hK - (p*J+q*K)*hL - (K*H-J*L)*h3
  have V : 2*m*n*v+t*u^2+4*t=0 := by linear_combination v*h2 - t*h0
  have hd : 2*(3*u+4*t)*m^2+t*(3*u^2+8*u*t+8*t^2)=0 := by
    unfold K J L H at det
    linear_combination det + 2*t^2*V
  have norm : L^2+H^2=4*(m^2-t^2) := by
    unfold L H
    linear_combination 4*m^2*h1 - (2*m*n-v*t)*h2 - t^2*h0
  have hm : m ≠ 0 := by
    intro h
    rw [h] at h2
    have hv : v ≠ 0 := by intro hv; rw [hv] at h0; nlinarith [sq_nonneg u]
    exact mul_ne_zero (neg_ne_zero.mpr hv) ht (by simpa using h2.symm)
  let s := (q*L+p*H)/(2*o)
  have hs : s^2=m^2-t^2 := by
    unfold s
    field_simp
    linear_combination -(p*L-q*H)*hL + (L^2+H^2)*h3 + o^2*norm
  have hn : s ≠ 0 := by
    intro hz
    have hp : 0<L^2 := by unfold L; positivity
    rw [hz] at hs
    nlinarith [sq_nonneg H]
  exact final_step m t u s ht hn hs hd

def K0 (a b c d e f g h : ℚ) :=
  a^2-b^2+c^2-d^2+(e^2-f^2+g^2-h^2)/2
def L0 (a b c d e f g h : ℚ) :=
  2*(a*c-b*d)+a*(e-g)-b*(f-h)+c*(e+g)-d*(f+h)+e^2-f^2-g^2+h^2

lemma frame (x y r m n t : ℚ) (hr : r ≠ 0) (ht : t ≠ 0) (ho : x^2+y^2 ≠ 0)
    (ha : (m+n)^2+2*r*t+t^2-1=0) (hc : r^2*((m-n)^2+t^2-1)-2*r*t=0)
    (hk : K0 (-(r+t)*x-(m+n)*y) (-(r+t)*y+(m+n)*x)
        (r*(m-n)*x-(r*t-1)*y) (r*(m-n)*y+(r*t-1)*x)
        (r*x-y) (r*y+x) (r*x+y) (r*y-x) = 0)
    (hl : L0 (-(r+t)*x-(m+n)*y) (-(r+t)*y+(m+n)*x)
        (r*(m-n)*x-(r*t-1)*y) (r*(m-n)*y+(r*t-1)*x)
        (r*x-y) (r*y+x) (r*x+y) (r*y-x) = 0) : False := by
  let u := r-1/r
  let v := r+1/r
  have hu : r*u=r^2-1 := by unfold u; field_simp
  have hv : r*v=r^2+1 := by unfold v; field_simp
  have h0 : v^2=u^2+4 := by unfold v u; field_simp; ring
  have h1 : m^2+n^2=1-t^2-u*t := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hr)
    linear_combination r^2*ha/2+hc/2+r*t*hu
  have h2 : 2*m*n= -v*t := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hr)
    linear_combination r^2*ha/2-hc/2+r*t*hv
  apply obstruction m n t u v (x^2-y^2) (2*x*y) (x^2+y^2) ht ho h0 h1 h2 (by ring)
  · apply mul_left_cancel₀ hr
    unfold K0 at hk
    linear_combination hk+(x^2-y^2)*(ha-hc) +
      ((x^2-y^2)*(3-2*t^2)-4*x*y*t*m)*hu + 4*x*y*t*n*hv
  · apply mul_left_cancel₀ (show 2*r ≠ 0 by positivity)
    unfold L0 at hl
    linear_combination hl-4*r*x*y*h1

lemma circles (a b c d e f g h : ℚ)
    (he : e^2+f^2=g^2+h^2) (ha : a^2+b^2=e^2+f^2) (hc : c^2+d^2=e^2+f^2)
    (hs : a*(e+g)+b*(f+h)+c*(e-g)+d*(f-h) = -2*(e^2+f^2))
    (hk : K0 a b c d e f g h=0) (hl : L0 a b c d e f g h=0)
    (hne : e ≠ g) (hng : e ≠ -g) (hna : a ≠ -e) (hnb : a ≠ -g) : False := by
  let x := (f-h)/2
  let y := (g-e)/2
  have hy : y ≠ 0 := by unfold y; exact div_ne_zero (sub_ne_zero.mpr hne.symm) (by norm_num)
  let o := x^2+y^2
  have ho : o ≠ 0 := by unfold o; positivity
  let r := (f+h)/(2*y)
  have e1 : e=r*x-y := by
    unfold r; field_simp
    unfold x y
    linear_combination -he/2
  have e2 : f=r*y+x := by unfold r; field_simp; unfold x; ring
  have g1 : g=r*x+y := by unfold y at *; linear_combination e1
  have g2 : h=r*y-x := by unfold x at *; linear_combination e2
  have hr : r ≠ 0 := by intro h0; rw [h0] at e1 g1; apply hng; linarith
  let t := -(a*x+b*y)/o-r
  let B := (b*x-a*y)/o
  let D := (c*x+d*y)/(r*o)
  let m := (B+D)/2
  let n := (B-D)/2
  have eB : m+n=B := by unfold m n; ring
  have eD : m-n=D := by unfold m n; ring
  have a1 : a= -(r+t)*x-(m+n)*y := by
    rw [eB]; unfold t B; field_simp; unfold o; ring
  have a2 : b= -(r+t)*y+(m+n)*x := by
    rw [eB]; unfold t B; field_simp; unfold o; ring
  rw [e1,e2,g1,g2] at hs
  have cd : d*x-c*y=(r*t-1)*o := by
    unfold t; field_simp; unfold o; linear_combination hs/2
  have c1 : c= r*(m-n)*x-(r*t-1)*y := by
    rw [eD]; unfold D; field_simp; unfold o at *; linear_combination -y*cd
  have c2 : d= r*(m-n)*y+(r*t-1)*x := by
    rw [eD]; unfold D; field_simp; unfold o at *; linear_combination x*cd
  rw [a1,a2,e1,e2] at ha
  rw [c1,c2,e1,e2] at hc
  have ah : (m+n)^2+2*r*t+t^2-1=0 := by
    apply mul_left_cancel₀ ho; unfold o; linear_combination ha
  have ch : r^2*((m-n)^2+t^2-1)-2*r*t=0 := by
    apply mul_left_cancel₀ ho; unfold o; linear_combination hc
  have ht : t ≠ 0 := by
    intro h0
    have hm : (m+n)^2=(1:ℚ)^2 := by rw [h0] at ah; linarith
    rw [h0] at a1
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hm with h1|h1
    · rw [h1] at a1; apply hnb; linarith
    · rw [h1] at a1; apply hna; linarith
  rw [a1,a2,c1,c2,e1,e2,g1,g2] at hk hl
  exact frame x y r m n t hr ht ho ah ch hk hl

/- Rows and columns are simultaneously ordered 0,+1,-1,+2,-2. On the
   four lines through the centre the entries come in opposite pairs.
   In the two other blocks we assume only distinctness and line equations. -/
theorem no_paired_cross (a b c d e f g h X Y Z W I J U V Q : ℚ)
    (hq1 : 2*(a^2+b^2)=Q) (hq2 : 2*(c^2+d^2)=Q)
    (hq3 : 2*(e^2+f^2)=Q) (hq4 : 2*(g^2+h^2)=Q)
    (R1 : a^2+c^2+e^2+X^2+Y^2=Q)
    (R2 : a^2+c^2+e^2+I^2+J^2=Q)
    (R3 : b^2+d^2+f^2+Z^2+W^2=Q)
    (R4 : b^2+d^2+f^2+U^2+V^2=Q)
    (C1 : a^2+c^2+g^2+Z^2+U^2=Q)
    (C2 : a^2+c^2+g^2+W^2+V^2=Q)
    (C3 : b^2+d^2+h^2+X^2+I^2=Q)
    (C4 : b^2+d^2+h^2+Y^2+J^2=Q)
    (s1 : a+c+e+X+Y=0) (s2 : b+d+f+Z+W=0)
    (s3 : a-c+g+Z+U=0) (s4 : b-d+h+X+I=0)
    (hne : e ≠ g) (hng : e ≠ -g) (hna : a ≠ -e) (hnb : a ≠ -g)
    (hyi : Y ≠ I) (hwu : W ≠ U) : False := by
  have hi : Y^2=I^2 := by linear_combination (R1-R2-C3+C4)/2
  have hu : W^2=U^2 := by linear_combination (R3-R4-C1+C2)/2
  have hy := (eq_or_eq_neg_of_sq_eq_sq _ _ hi).resolve_left hyi
  have hw := (eq_or_eq_neg_of_sq_eq_sq _ _ hu).resolve_left hwu
  have col1 : a^2+c^2+g^2+Z^2+W^2=Q := by linear_combination C1+hu
  have col3 : b^2+d^2+h^2+X^2+Y^2=Q := by linear_combination C3+hi
  have p1 : (a+c+e)^2+(b-d+h)^2=2*(X^2+Y^2) := by
    have h1 : b-d+h+X-Y=0 := by linear_combination s4-hy
    linear_combination (a+c+e-X-Y)*s1 + (b-d+h-X+Y)*h1
  have p2 : (b+d+f)^2+(a-c+g)^2=2*(Z^2+W^2) := by
    have h2 : a-c+g+Z-W=0 := by linear_combination s3-hw
    linear_combination (b+d+f-Z-W)*s2 + (a-c+g-Z+W)*h2
  apply circles a b c d e f g h _ _ _ _ _ _ hne hng hna hnb
  · linear_combination (hq3-hq4)/2
  · linear_combination (hq1-hq3)/2
  · linear_combination (hq2-hq3)/2
  · linear_combination (p1+p2)/2+R1+R3-hq1-hq2+hq3/4-hq4/4
  · unfold K0; linear_combination R1-col3-hq3/4+hq4/4
  · unfold L0; linear_combination (p1-p2+R1-R3-col1+col3)/2
end Boyer
#print axioms Boyer.no_paired_cross
