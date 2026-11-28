import OMAStatements.S_oeis_a005430
import Mathlib.Tactic

open OMA.S_oeis_a005430 Finset Polynomial

namespace AperyMotzkin

private def apery (n : ℕ) := n * (2*n).choose n

private def marked (n : ℕ) :=
  n * ∑ j ∈ Finset.range n, (n-1).choose j * j.choose (j/2)

private lemma lifted (p w : ℤ[X]) (c : ℤ) (m : ℕ) :
    (p*(w+C c*X)^m).coeff m =
      ∑ j ∈ range (m+1), (m.choose j : ℤ)*c^(m-j)*(p*w^j).coeff j := by
  rw [add_pow, Finset.mul_sum, Polynomial.finsetSum_coeff]
  apply sum_congr rfl
  intro j hj
  have h : j ≤ m := by have := mem_range.mp hj; omega
  have rearrange : p * (w^j * (C c * X)^(m-j) * (m.choose j : ℤ[X])) =
      C ((m.choose j : ℤ)*c^(m-j)) * ((p*w^j)*X^(m-j)) := by
    simp only [mul_pow, map_mul, map_pow, map_natCast]
    ring
  rw [rearrange, coeff_C_mul, coeff_mul_X_pow', if_pos (by omega), show m-(m-j) = j by omega]

private lemma evenCoe (j d : ℕ) :
    (((1+X^2)^j : ℤ[X]).coeff d) = if 2 ∣ d then (j.choose (d/2) : ℤ) else 0 := by
  have e : (1+X^2)^j = expand ℤ 2 ((1+X)^j : ℤ[X]) := by simp [expand_X]
  rw [e, coeff_expand (by decide : 0 < 2), coeff_one_add_X_pow]

private lemma middle (j : ℕ) :
    (((1+X)*(1+X^2)^j : ℤ[X]).coeff j) = (j.choose (j/2) : ℤ) := by
  cases j with
  | zero => simp
  | succ m =>
    rw [add_mul, one_mul, coeff_add, coeff_X_mul, evenCoe, evenCoe]
    by_cases h : 2 ∣ m+1
    · have k : ¬ 2 ∣ m := by omega
      simp [h,k]
    · have k : 2 ∣ m := by omega
      simp [h,k,show m/2 = (m+1)/2 by omega]

private lemma firstCoe (j : ℕ) :
    (((1+X)*((1+X)^2)^j : ℤ[X]).coeff j) = ((2*j+1).choose j : ℤ) := by
  rw [← pow_mul, ← pow_succ', coeff_one_add_X_pow]

private lemma identity (m : ℕ) :
    (∑ j ∈ range (m+1), (m.choose j : ℤ)*(-1 : ℤ)^(m-j)*((2*j+1).choose j : ℤ)) =
      ∑ j ∈ range (m+1), (m.choose j : ℤ)*(j.choose (j/2) : ℤ) := by
  have lhs := lifted (1+X) ((1+X)^2) (-1) m
  have rhs := lifted (1+X) (1+X^2) 1 m
  simp only [firstCoe] at lhs
  simp only [middle, one_pow, mul_one] at rhs
  have same : ((1+X)^2 + C (-1)*X : ℤ[X]) = (1+X^2)+C 1*X := by simp; ring
  rw [← lhs, same, rhs]

private lemma central (j : ℕ) : ((2*(j+1)).choose (j+1) : ℤ) = 2*((2*j+1).choose j : ℤ) := by
  have h : (2*(j+1)).choose (j+1) = 2*(2*j+1).choose j := by
    rw [show 2*(j+1) = (2*j+1)+1 by omega, Nat.choose_succ_succ, Nat.choose_symm_half]
    omega
  exact_mod_cast h

private theorem marked_transform : ∀ n : ℕ,
    (∑ k ∈ range (n+1), (-1 : ℤ)^(n-k) * n.choose k * apery k) = 2 * (marked n : ℤ) := by
  intro n
  cases n with
  | zero => simp [apery,marked]
  | succ m =>
    rw [sum_range_succ']
    simp only [apery, Nat.zero_mul, Nat.cast_zero, mul_zero, add_zero]
    calc
      _ = (2*((m:ℤ)+1)) *
          ∑ j ∈ range (m+1), (m.choose j : ℤ)*(-1 : ℤ)^(m-j)*((2*j+1).choose j : ℤ) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        have h : ((m+1).choose (j+1) : ℤ)*((j:ℤ)+1) = ((m:ℤ)+1)*(m.choose j : ℤ) := by
          exact_mod_cast (Nat.add_one_mul_choose_eq m j).symm
        push_cast
        rw [AperyMotzkin.central]
        linear_combination (-1 : ℤ)^(m-j)*(2*((2*j+1).choose j : ℤ))*h
      _ = _ := by
        rw [AperyMotzkin.identity]
        simp [marked, Nat.cast_sum, Nat.cast_mul]
        ring

private lemma marked_eq (n : ℕ) : A132894 n = (marked n : ℤ) := by
  cases n with
  | zero => simp [marked, A132894]
  | succ m =>
    have hr :
        (∑ j ∈ range (m+1), (m.choose j : ℤ) * ((m-j).choose ((m-j)/2) : ℤ)) =
          ∑ j ∈ range (m+1), (m.choose j : ℤ) * (j.choose (j/2) : ℤ) := by
      calc _ = ∑ j ∈ range (m+1), (m.choose (m-j) : ℤ) * ((m-j).choose ((m-j)/2) : ℤ) := by
             apply sum_congr rfl
             intro j hj
             have hj' : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
             rw [Nat.choose_symm hj']
           _ = _ := by simpa only [Nat.add_sub_cancel] using
               (sum_range_reflect (fun j => (m.choose j : ℤ) * (j.choose (j/2) : ℤ)) (m+1))
    have expand : (marked (m+1) : ℤ) =
        ((m:ℤ)+1) * ∑ j ∈ range (m+1), (m.choose j : ℤ) * (j.choose (j/2) : ℤ) := by
      simp [marked, Nat.cast_sum, Nat.cast_mul]
    rw [expand, ← hr, mul_sum, A132894, sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    apply sum_congr rfl
    intro j _
    have h : ((m+1).choose (j+1) : ℤ)*((j:ℤ)+1) = ((m:ℤ)+1)*(m.choose j : ℤ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq m j).symm
    simp only [Nat.cast_add_one, Nat.succ_sub_succ_eq_sub]
    linear_combination ((m-j).choose ((m-j)/2) : ℤ) * h

end AperyMotzkin

theorem OMA.solution : type_of% @OMA.S_oeis_a005430.main := by
  intro n
  rw [AperyMotzkin.marked_eq]
  simpa only [a, AperyMotzkin.apery, Nat.cast_mul] using AperyMotzkin.marked_transform n
