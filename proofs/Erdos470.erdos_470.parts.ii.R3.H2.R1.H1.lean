import OMAReductions.R_Erdos470_erdos_470_parts_ii_R3_H2_R1
import Mathlib

/-!
# A quotient and remainder test for primitive weird numbers

For `h = u+t`, the excess of the divisor sum over twice the number is
`2Mh+M+r`. It lies above all blocks with at most `h` prime terms and below
every block with at least `h+1` prime terms. This argument applies to every
pair of nonnegative coefficients in the blocks.

Lean formalization by Koa Okano (@KoaOkano) with OpenAI Codex.
-/

namespace OMA.PrimitiveWeirdWindows

open OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R1

private lemma excessIdentity (M a b u t r : ℤ)
    (offset : a = b+4+2*u) (prod : (a-1)*(b+1) = 2*M*t+r) :
    (M-1)*(2*M-a+1)*(2*M+b+1) =
      M*(2*M-a)*(2*M+b) + (2*M*(u+t)+M+r) := by
  linear_combination M*offset + prod

theorem gap : H1 := by
  intro M a b u t r hw
  obtain ⟨positive, small, offset, prod, left, right⟩ := hw
  let p := 2*M-a
  let q := 2*M+b
  let h := u+t
  let E := 2*M*h+M+r
  let S := (M-1)*(p+1)*(q+1)
  have split : p+a=2*M := by dsimp [p]; omega
  have pq : p < q := by dsimp [q]; omega
  have exactSum : S = M*p*q + E := by
    dsimp [S,E,h,p,q]
    have a1 : 1 ≤ a := by omega
    have a2 : a ≤ 2*M := by omega
    zify [positive, a1, a2] at offset prod ⊢
    exact excessIdentity _ _ _ _ _ _ offset prod
  have low : h*q+M ≤ E := by
    dsimp [q,E,h]
    nlinarith only [left]
  have high : E < (h+1)*p := by
    have expanded := congrArg (fun x : ℕ => (h+1)*x) split
    change r+(h+1)*a < M at right
    dsimp [E]
    nlinarith only [right, expanded]
  have Epos : 0 < E := by dsimp [E]; omega
  change M < p ∧ M < q ∧ p ≠ q ∧ M*p*q < S ∧ _
  refine ⟨by omega, by dsimp [q]; omega, pq.ne, by omega, ?_⟩
  intro i j bad
  change i*p+j*q ≤ S-M*p*q ∧ S-M*p*q < i*p+j*q+M at bad
  have calcE : S-M*p*q = E := by omega
  rw [calcE] at bad
  by_cases n : i+j ≤ h
  · have x := Nat.mul_le_mul_left i pq.le
    have y := Nat.mul_le_mul_right q n
    nlinarith only [x, y, low, bad.2]
  · have n' : h+1 ≤ i+j := by omega
    have x := Nat.mul_le_mul_left j pq.le
    have y := Nat.mul_le_mul_right p n'
    nlinarith only [x, y, high, bad.1]

end OMA.PrimitiveWeirdWindows

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R1.H1 :=
  OMA.PrimitiveWeirdWindows.gap
