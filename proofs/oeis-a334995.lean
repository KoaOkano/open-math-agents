import OMAStatements.S_oeis_a334995

/-!
For a pair (x,y) of consecutive Fibonacci numbers, the triangle's doubled
area is P(x,y) = x²(2y−x)(2y²−2xy+3x²−2). The sign of the oriented area
is Cassini's alternating sign. Advancing the pair by (x,y) ↦ (y,x+y)
then gives Barker's eighth-order recurrence as a polynomial identity.
The triangle itself was studied in Fibonacci Quarterly problem B-1172.
-/

namespace FibonacciTriangle

open OMA.S_oeis_a334995

private abbrev Pair := ℤ × ℤ
private def fc (n : ℕ) : Pair := (F n, F (n+1))
private def advance (z : Pair) : Pair := (z.2, z.1 + z.2)
private def combine (z w : Pair) : Pair :=
  ((z.2-z.1)*w.1 + z.1*w.2, z.1*w.1 + z.2*w.2)

private theorem fc_succ (n : ℕ) : fc (n+1) = advance (fc n) := by
  apply Prod.ext
  · rfl
  · change (Nat.fib (n+2) : ℤ) = (Nat.fib n : ℤ) + (Nat.fib (n+1) : ℤ)
    exact_mod_cast (Nat.fib_add_two (n := n))

private theorem fc_add (n m : ℕ) : fc (n+m) = combine (fc n) (fc m) := by
  induction m with
  | zero => simp [fc, F, combine]
  | succ m ih =>
    rw [Nat.add_succ, fc_succ (n+m), fc_succ m, ih]
    apply Prod.ext <;> simp [advance, combine] <;> ring

private def multiple (z : Pair) : ℕ → Pair
  | 0 => (0,1)
  | k+1 => combine (multiple z k) z

private theorem fc_mul (k n : ℕ) : fc (k*n) = multiple (fc n) k := by
  induction k with
  | zero => simp [fc, F, multiple]
  | succ k ih => rw [Nat.succ_mul, fc_add, ih, multiple]

private theorem F_mul (k n : ℕ) : F (k*n) = (multiple (fc n) k).1 :=
  congrArg Prod.fst (fc_mul k n)

private def signed (z : Pair) : ℤ :=
  ((multiple z 3).1-z.1) * ((multiple z 6).1-(multiple z 2).1) -
  ((multiple z 5).1-z.1) * ((multiple z 4).1-(multiple z 2).1)

private theorem geometric (n : ℕ) : a n = (signed (fc n)).natAbs := by
  unfold a twiceArea signed
  rw [show n+n = 2*n by omega, show n+2*n = 3*n by omega,
      show n+3*n = 4*n by omega, show n+4*n = 5*n by omega,
      show n+5*n = 6*n by omega]
  simp only [F_mul]
  rfl

private def cassini (z : Pair) : ℤ := z.2^2-z.1*z.2-z.1^2
private def scale (z : Pair) : ℤ := z.1^2*(2*z.2-z.1)
private def P (z : Pair) : ℤ := scale z * (2*z.2^2-2*z.1*z.2+3*z.1^2-2)

private theorem alternating (n : ℕ) : cassini (fc n) = 1 ∨ cassini (fc n) = -1 := by
  induction n with
  | zero => left; norm_num [fc, F, cassini]
  | succ n ih =>
    have h (z : Pair) : cassini (advance z) = -cassini z := by
      simp [cassini, advance]; ring
    rw [fc_succ, h]
    rcases ih with h₁ | h₁ <;> rw [h₁] <;> norm_num

private theorem expansion (z : Pair) :
    signed z = cassini z * (P z + scale z * (1 - (cassini z)^2)) := by
  rcases z with ⟨x,y⟩
  simp only [signed, multiple, combine, scale, P, cassini]
  ring

private theorem nonneg (n : ℕ) : 0 ≤ P (fc n) := by
  by_cases hn : n = 0
  · subst n; norm_num [P, scale, fc, F]
  · have hx : 1 ≤ (fc n).1 := by
      change (1 : ℤ) ≤ (Nat.fib n : ℤ)
      exact_mod_cast (Nat.fib_pos.mpr (by omega : 0 < n))
    have hy : (fc n).1 ≤ (fc n).2 := by
      change (Nat.fib n : ℤ) ≤ (Nat.fib (n+1) : ℤ)
      exact_mod_cast Nat.fib_mono (show n ≤ n+1 by omega)
    unfold P scale
    apply mul_nonneg
    · exact mul_nonneg (sq_nonneg _) (by omega)
    · have hxy := mul_nonneg (show 0 ≤ (fc n).2 by omega) (sub_nonneg.mpr hy)
      have hx2 := mul_nonneg (show 0 ≤ (fc n).1-1 by omega) (show 0 ≤ (fc n).1+1 by omega)
      nlinarith

private theorem value (n : ℕ) : (a n : ℤ) = P (fc n) := by
  rw [geometric, Int.natCast_natAbs, expansion]
  rcases alternating n with h | h <;> rw [h] <;> simp [abs_of_nonneg (nonneg n)]

private def shift (z : Pair) : ℕ → Pair
  | 0 => z
  | k+1 => advance (shift z k)

private theorem fc_shift (m k : ℕ) : fc (m+k) = shift (fc m) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, fc_succ, ih, shift]

private theorem polynomial_identity (z : Pair) :
    P (shift z 8) = 10*P (shift z 7) + 31*P (shift z 6) - 190*P (shift z 5)
      - 236*P (shift z 4) + 190*P (shift z 3) + 31*P (shift z 2)
      - 10*P (shift z 1) - P z := by
  rcases z with ⟨x,y⟩
  simp only [shift, advance, P, scale]
  ring

private theorem from_index (m : ℕ) :
    (a (m+8) : ℤ) = 10*a (m+7) + 31*a (m+6) - 190*a (m+5) - 236*a (m+4)
      + 190*a (m+3) + 31*a (m+2) - 10*a (m+1) - a m := by
  simp only [value, fc_shift]
  exact polynomial_identity (fc m)

theorem result : type_of% @OMA.S_oeis_a334995.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m+8 := ⟨n-8, by omega⟩
  simpa only [show m+8-1 = m+7 by omega,
    show m+8-2 = m+6 by omega,
    show m+8-3 = m+5 by omega,
    show m+8-4 = m+4 by omega,
    show m+8-5 = m+3 by omega,
    show m+8-6 = m+2 by omega,
    show m+8-7 = m+1 by omega,
    show m+8-8 = m by omega] using from_index m

end FibonacciTriangle

theorem OMA.solution : type_of% @OMA.S_oeis_a334995.main := FibonacciTriangle.result
