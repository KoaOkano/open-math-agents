import OMAStatements.S_mo_409517
import Mathlib.Data.Nat.Choose.Lucas

/-!
Lucas's theorem turns the binomial filter into independent digit bounds.
On each digit interval the alternating sum of a polynomial with
nonnegative coefficients can be grouped into forward differences. For
the factor (1+t)f(t) supplied by the weight recurrence the resulting
polynomial has constant term at least f(0). Induction on base-p digits
therefore bounds the original sum below by one.
-/

namespace PrimeDigitTransform

open OMA.S_mo_409517 Finset

/-- Expressions with nonnegative coefficients in one integer variable. -/
private inductive Expr
  | const (c : ℕ)
  | var
  | add (f g : Expr)
  | mul (f g : Expr)

private def ev : Expr → ℕ → ℤ
  | .const c, _ => c
  | .var, t => t
  | .add f g, t => ev f t + ev g t
  | .mul f g, t => ev f t * ev g t

private theorem ev_nonneg (f : Expr) (t : ℕ) : 0 ≤ ev f t := by
  induction f with
  | const c => exact Int.natCast_nonneg c
  | var => exact Int.natCast_nonneg t
  | add f g hf hg => exact add_nonneg hf hg
  | mul f g hf hg => exact mul_nonneg hf hg

private def translate (r : ℕ) : Expr → Expr
  | .const c => .const c
  | .var => .add .var (.const r)
  | .add f g => .add (translate r f) (translate r g)
  | .mul f g => .mul (translate r f) (translate r g)

private theorem ev_translate (f : Expr) (r t : ℕ) :
    ev (translate r f) t = ev f (t+r) := by
  induction f <;> simp_all [translate, ev]

private def diff : Expr → Expr
  | .const _ => .const 0
  | .var => .const 1
  | .add f g => .add (diff f) (diff g)
  | .mul f g => .add (.mul (diff f) (.add g (diff g))) (.mul f (diff g))

private theorem ev_diff (f : Expr) (t : ℕ) :
    ev f (t+1) = ev f t + ev (diff f) t := by
  induction f <;> simp_all [ev, diff] <;> ring

private def altSum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => f 0
  | r+1 => f (r+1) - altSum f r

private theorem signed_sum (f : ℕ → ℤ) (r : ℕ) :
    ∑ j ∈ range (r+1), (-1 : ℤ)^(r+j) * f j = altSum f r := by
  induction r with
  | zero => simp [altSum]
  | succ r ih =>
    rw [sum_range_succ]
    have flip (j : ℕ) : (-1 : ℤ)^(r+1+j) * f j = -((-1 : ℤ)^(r+j) * f j) := by
      rw [show r+1+j = (r+j)+1 by omega, pow_succ]
      ring
    have last_eq : (-1 : ℤ)^((r+1)+(r+1)) = 1 := by
      rw [← Nat.two_mul, pow_mul]
      norm_num
    simp only [last_eq, one_mul]
    simp_rw [flip]
    rw [sum_neg_distrib, ih, altSum]
    ring

private def alternate (f : Expr) : ℕ → Expr
  | 0 => f
  | 1 => diff f
  | r+2 => .add (alternate f r) (translate (r+1) (diff f))

private theorem ev_alternate (f : Expr) (t r : ℕ) :
    altSum (fun j => ev f (t+j)) r = ev (alternate f r) t := by
  induction r using Nat.twoStepInduction with
  | zero => simp [altSum, alternate]
  | one => simp [altSum, alternate, ev_diff f t]
  | more r h _ =>
    simp only [altSum, alternate, ev, ev_translate, ← h]
    have hinc := ev_diff f (t+(r+1))
    rw [show t+(r+2) = (t+(r+1))+1 by omega, hinc]
    ring

private def weighted (f : Expr) : Expr := .mul (.add (.const 1) .var) f

private theorem constant_bound (f : Expr) (r : ℕ) :
    ev f 0 ≤ ev (alternate (weighted f) r) 0 := by
  induction r using Nat.twoStepInduction with
  | zero => simp [alternate, weighted, ev]
  | one =>
    have h := ev_nonneg (diff f) 0
    simp [alternate, weighted, diff, ev]
    linarith
  | more r hr _ =>
    exact hr.trans (le_add_of_nonneg_right (ev_nonneg (translate (r+1) (diff (weighted f))) 0))

private theorem digit_step (p i j : ℕ) (hp : 1 < p) (hj : j < p) :
    weight p (p*i+j) = weight p i + j ∧
    a p (p*i+j) = (1 + (weight p i : ℤ) + j) * a p i := by
  by_cases hz : j ≠ 0 ∨ i ≠ 0
  · have hd := Nat.digits_add p hp j i hj hz
    rw [Nat.add_comm j (p*i)] at hd
    simp only [weight, a, hd, List.sum_cons, digitProduct]
    push_cast
    constructor <;> ring
  · push Not at hz
    rcases hz with ⟨rfl,rfl⟩
    simp [weight, a, digitProduct]


private def coeff (p n k : ℕ) : ℤ :=
  if p ∣ n.choose k then 0 else (-1 : ℤ)^(weight p n + weight p k) * a p k

private def transform (p n : ℕ) (f : Expr) : ℤ :=
  ∑ k ∈ range (n+1), coeff p n k * ev f (weight p k)

private theorem digit_mask (p m r i j : ℕ) (hp : p.Prime) (hr : r < p) (hj : j < p) :
    p ∣ (p*m+r).choose (p*i+j) ↔ p ∣ m.choose i ∨ r < j := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=p*m+r) (k:=p*i+j)
  have hmod (a b : ℕ) (hb : b < p) :
      (p*a+b)%p=b ∧ (p*a+b)/p=a := by
    constructor
    · simp [Nat.add_mod, Nat.mod_eq_of_lt hb]
    · rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hb, Nat.add_zero]
  rw [(hmod m r hr).1, (hmod i j hj).1, (hmod m r hr).2, (hmod i j hj).2] at h
  rw [h.dvd_iff (dvd_refl p), hp.dvd_mul]
  by_cases hle : j ≤ r
  · have hnd : ¬ p ∣ r.choose j := by
      intro hdiv
      have hf : p ∣ r.factorial := by
        rw [← Nat.choose_mul_factorial_mul_factorial hle]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdiv _) _
      exact (not_le_of_gt hr) ((Nat.Prime.dvd_factorial hp).mp hf)
    simp [hnd, Nat.not_lt.mpr hle]
  · have hlt : r < j := by omega
    simp [Nat.choose_eq_zero_of_lt hlt, hlt]

private theorem term_step (p m r i j : ℕ) (hp : p.Prime) (hr : r < p) (hj : j < p)
    (f : Expr) :
    coeff p (p*m+r) (p*i+j) * ev f (weight p (p*i+j)) =
      if j ≤ r then coeff p m i * ((-1 : ℤ)^(r+j) * ev (weighted f) (weight p i+j)) else 0 := by
  obtain ⟨hw, ha⟩ := digit_step p i j hp.one_lt hj
  have hn := (digit_step p m r hp.one_lt hr).1
  have hpow : (-1 : ℤ)^(weight p m+r+(weight p i+j)) =
      (-1 : ℤ)^(weight p m+weight p i) * (-1 : ℤ)^(r+j) := by
    rw [← pow_add]
    congr 1
    omega
  by_cases hd : p ∣ m.choose i <;> by_cases hl : j ≤ r <;>
    simp [coeff, digit_mask p m r i j hp hr hj, hd, hl,
      show (r < j) ↔ ¬ j ≤ r by omega, hw, hn, ha, weighted, ev, hpow]
  all_goals ring

private theorem sum_blocks (m p : ℕ) (f : ℕ → ℤ) :
    ∑ k ∈ range (m*p), f k = ∑ i ∈ range m, ∑ j ∈ range p, f (p*i+j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    simp [Nat.mul_comm]

private theorem transform_step (p m r : ℕ) (hp : p.Prime) (hr : r < p) (f : Expr) :
    transform p (p*m+r) f = transform p m (alternate (weighted f) r) := by
  unfold transform
  have hsize : p*m+r+1 ≤ (m+1)*p := by rw [Nat.succ_mul, Nat.mul_comm m p]; omega
  rw [sum_subset (range_mono hsize) (by
    intro k _ h
    have hk : p*m+r < k := by
      simp only [mem_range, not_lt] at h
      omega
    simp [coeff, Nat.choose_eq_zero_of_lt hk])]
  rw [sum_blocks]
  apply sum_congr rfl
  intro i _
  calc
    (∑ j ∈ range p, coeff p (p*m+r) (p*i+j) * ev f (weight p (p*i+j))) =
        ∑ j ∈ range p, if j ≤ r then coeff p m i *
          ((-1 : ℤ)^(r+j) * ev (weighted f) (weight p i+j)) else 0 := by
      apply sum_congr rfl
      intro j hj
      exact term_step p m r i j hp hr (mem_range.mp hj) f
    _ = coeff p m i * ∑ j ∈ range (r+1), (-1 : ℤ)^(r+j) * ev (weighted f) (weight p i+j) := by
      rw [← sum_filter, mul_sum]
      congr 1
      ext j
      simp
      omega
    _ = coeff p m i * ev (alternate (weighted f) r) (weight p i) := by
      rw [signed_sum, ev_alternate]

private theorem transform_bound (p : ℕ) (hp : p.Prime) (n : ℕ) :
    ∀ f : Expr, ev f 0 ≤ transform p n f := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f
    by_cases hz : n = 0
    · subst n
      simp [transform, coeff, weight, a, digitProduct, hp.not_dvd_one]
    · have hd : n/p < n := Nat.div_lt_self (by omega) hp.one_lt
      have h := transform_step p (n/p) (n%p) hp (Nat.mod_lt _ hp.pos) f
      rw [Nat.div_add_mod] at h
      rw [h]
      exact (constant_bound f (n%p)).trans (ih (n/p) hd _)

theorem result : type_of% @OMA.S_mo_409517.main := by
  intro p n hp
  have hs (s t : ℕ) :
      (if Even ((s : ℤ)-(t : ℤ)) then (1 : ℤ) else -1) = (-1 : ℤ)^(s+t) := by
    rw [neg_one_pow_eq_ite]
    have he : Even ((s : ℤ)-(t : ℤ)) ↔ Even (s+t) := by
      rw [Int.even_iff, Nat.even_iff]
      omega
    simp only [he]
  have heq : b p n = transform p n (.const 1) := by
    unfold b transform
    apply sum_congr rfl
    intro k _
    simp [coeff, ev, hs]
  rw [heq]
  exact lt_of_lt_of_le (by decide : (0 : ℤ) < 1) (transform_bound p hp n (.const 1))

end PrimeDigitTransform

theorem OMA.solution : type_of% @OMA.S_mo_409517.main := PrimeDigitTransform.result
