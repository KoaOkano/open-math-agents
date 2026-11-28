import OMAStatements.S_oeis_a255401
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum.Prime

/-!
The integer 6416107017 is the product of four distinct primes. Its
sixteen divisors, in order, have binary weights one through sixteen.
This refutes the proposed maximum of eight divisors in A255401.
-/

namespace DivisorWeightCounterexample

open OMA.S_oeis_a255401

private def ds : Finset ℕ :=
  {1, 3, 19, 57, 1163, 3489, 22097, 66291, 96787, 290361, 1838953,
   5516859, 112563281, 337689843, 2138702339, 6416107017}

private theorem card_prime {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  rw [hp.divisors]
  simp [Ne.symm hp.ne_one]

private theorem count : (6416107017 : ℕ).divisors.card = 16 := by
  change ((3 * 19 * 1163) * 96787 : ℕ).divisors.card = 16
  rw [Nat.Coprime.card_divisors_mul (show Nat.Coprime (3*19*1163) 96787 by decide +kernel),
      Nat.Coprime.card_divisors_mul (show Nat.Coprime (3*19) 1163 by decide +kernel),
      Nat.Coprime.card_divisors_mul (show Nat.Coprime 3 19 by decide +kernel),
      card_prime (show Nat.Prime 3 by decide +kernel),
      card_prime (show Nat.Prime 19 by decide +kernel),
      card_prime (show Nat.Prime 1163 by decide +kernel),
      card_prime (show Nat.Prime 96787 by norm_num1)]

private theorem divisors_eq : (6416107017 : ℕ).divisors = ds := by
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · have h : ∀ d ∈ ds, d ∣ 6416107017 := by decide +kernel
    exact fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by decide⟩
  · rw [count]
    decide +kernel

private theorem property : HasDivisorDigitProperty 6416107017 := by
  refine ⟨by decide, ?_⟩
  rw [divisors_eq]
  decide +kernel

theorem result : ¬ (type_of% @OMA.S_oeis_a255401.main) := by
  intro h
  have sixteen : 16 ∈ {k : ℕ | ∃ m : ℕ, HasDivisorDigitProperty m ∧ m.divisors.card = k} :=
    ⟨6416107017, property, count⟩
  have impossible : 16 ≤ 8 := h.2.2 sixteen
  exact (by decide : ¬ (16 ≤ 8)) impossible

end DivisorWeightCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a255401.main) :=
  DivisorWeightCounterexample.result
