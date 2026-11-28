import UnitarySquareSieve
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-!
# Restrictions on the exponents of two and three in a unitary perfect number

Assume three is the unique odd prime whose square divides the number. At
each positive binary valuation there is a whole arithmetic progression that
the exponent of two cannot occupy, and one that the exponent of three cannot
occupy. The primes specifying these progressions depend only on the base and
the chosen valuation.
-/

namespace KoaOkano.UnitarySquareSieve

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem no_square_in_factors {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
    (¬ q^2 ∣ 2^(n.factorization 2)+1) ∧ (¬ q^2 ∣ 3^(n.factorization 3)+1) := by
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    have upper : ¬ 2 ≤ n.factorization r := fun he =>
      hr3 ((onlyThree r).mp ⟨pr, hr2, (pr.pow_dvd_iff_le_factorization h.2.ne').mpr he⟩)
    omega
  have threeDiv : 3 ∣ n := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans
    (((onlyThree 3).mpr rfl).2.2)
  have threeMem : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, threeDiv, h.2.ne'⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one h threeMem (by decide) hs
  have impossible := S_sq hP (prime_dvd_prime_pow (by decide : Nat.Prime 3)) balance
    hq hq2 (fun hm => hq3 (Finset.mem_singleton.mp hm))
  rw [← sq] at impossible
  constructor
  · exact fun hd => impossible ((dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _))
  · intro hd
    rw [Nat.add_comm] at hd
    exact impossible (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)

/-- The same prime excludes a progression of exponents for every number in the
single-repeated-odd-prime-three branch of the canonical reduction. -/
theorem forbidden_exponents (base t : ℕ) (which : base = 2 ∨ base = 3) (ht : 0 < t) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∣ base^(2^t)+1 ∧
      ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
        (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
        ∀ m : ℕ, Odd m → n.factorization base ≠ 2^t*q*m := by
  obtain ⟨q,hq,hq2,hq3,root,lift⟩ := square_progressions base t which ht
  refine ⟨q,hq,hq2,hq3,root,fun n hn h3 m hm eqn => ?_⟩
  have obstruction := no_square_in_factors hn h3 hq hq2 hq3
  have divides := lift m hm
  rw [← eqn] at divides
  rcases which with rfl | rfl
  · exact obstruction.1 divides
  · exact obstruction.2 divides

end KoaOkano.UnitarySquareSieve
