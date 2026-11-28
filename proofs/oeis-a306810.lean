import OMAStatements.S_oeis_a306810

/-!
The alternating binomial transform takes the forward differences of Euler's
partial quotients at zero. On the positive indices each of the three residue
classes is affine, so the second difference of step three vanishes. Expanding
the shift identity gives Barker's five-term recurrence.
-/

namespace EulerQuotientTransform

open OMA.S_oeis_a306810 Finset Function

private def f (k : ℕ) : ℤ := b k
private abbrev D := fwdDiff (G := ℤ) (1 : ℕ)

private theorem as_diff (n : ℕ) : a n = (D^[n] f) 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  unfold a
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have sign : (-1 : ℤ)^(n+k) = (-1 : ℤ)^(n-k) := by
    rw [show n+k = (n-k)+2*k by omega, pow_add, pow_mul]
    norm_num
  simp [f, sign]

private theorem stride (n : ℕ) : f (n+7) - 2 * f (n+4) + f (n+1) = 0 := by
  simp only [f, b]
  split_ifs <;> omega

private theorem stride_diff (m n : ℕ) :
    (D^[m] f) (n+7) - 2*(D^[m] f) (n+4) + (D^[m] f) (n+1) = 0 := by
  induction m generalizing n with
  | zero => exact stride n
  | succ m ih =>
    simp only [Function.iterate_succ_apply', fwdDiff, Nat.add_assoc, Nat.reduceAdd]
    have hs := ih (n+1)
    simp only [Nat.add_assoc, Nat.reduceAdd] at hs
    linarith only [hs, ih n]

private theorem shift_identity (g : ℕ → ℤ) :
    (D^[7] g) 0 + 7*(D^[6] g) 0 + 21*(D^[5] g) 0 + 33*(D^[4] g) 0 +
      27*(D^[3] g) 0 + 9*(D^[2] g) 0 = g 7 - 2*g 4 + g 1 := by
  norm_num [fwdDiff_iter_eq_sum_shift, sum_range_succ, Nat.choose, zsmul_eq_mul]
  ring

theorem result : type_of% @OMA.S_oeis_a306810.main := by
  intro n hn
  obtain ⟨j,rfl⟩ : ∃ j, n=j+7 := ⟨n-7,by omega⟩
  have h := shift_identity (D^[j] f)
  have zero := stride_diff j 0
  simp only [zero_add] at zero
  simp only [← Function.iterate_add_apply] at h
  simp only [Nat.add_comm 7 j, Nat.add_comm 6 j, Nat.add_comm 5 j,
    Nat.add_comm 4 j, Nat.add_comm 3 j, Nat.add_comm 2 j] at h
  simp only [show j+7-1=j+6 by omega, show j+7-2=j+5 by omega,
    show j+7-3=j+4 by omega, show j+7-4=j+3 by omega, show j+7-5=j+2 by omega, as_diff]
  linarith only [h,zero]

end EulerQuotientTransform

theorem OMA.solution : type_of% @OMA.S_oeis_a306810.main := EulerQuotientTransform.result
