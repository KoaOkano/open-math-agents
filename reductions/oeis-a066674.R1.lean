import OMAStatements.S_oeis_a066674
import Mathlib.NumberTheory.PrimesCongruentOne

/-!
Bjorn Poonen observed on January 6, 2013 that the least positive integer whose totient
is divisible by a prime p is the lesser of p² and the least prime congruent to 1 modulo p.
The proof below also classifies every integer whose totient is divisible by p.
The remaining hypotheses ask for primes below p² in the two nonzero classes modulo 3.
Source: https://oeis.org/A066674/internal
Lean statement by Sudharsan Rajendiran.
-/
-- Credit: @KoaOkano

namespace OMA.R_oeis_a066674_R1

open OMA.S_oeis_a066674

private theorem mod_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    q % p = 1 ↔ p ∣ q - 1 := by
  have eq : q % p = 1 ↔ q ≡ 1 [MOD p] := by
    change q % p = 1 ↔ q % p = 1 % p
    rw [Nat.mod_eq_of_lt hp.one_lt]
  rw [eq]
  exact ⟨fun h => (Nat.modEq_iff_dvd' hq.pos).1 h.symm,
    fun h => ((Nat.modEq_iff_dvd' hq.pos).2 h).symm⟩

private theorem divides_square_totient {p : ℕ} (hp : p.Prime) : p ∣ (p ^ 2).totient := by
  rw [Nat.totient_prime_pow hp (by decide : 0 < 2)]
  simp

/-- The precise alternatives in Euler's product formula. -/
theorem dvd_totient_iff {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    p ∣ m.totient ↔ p ^ 2 ∣ m ∨ ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % p = 1 := by
  constructor
  · intro hd
    rw [Nat.totient_eq_prod_factorization (by omega : m ≠ 0)] at hd
    change p ∣ ∏ q ∈ m.primeFactors, q ^ (m.factorization q - 1) * (q - 1) at hd
    obtain ⟨q, hq, h⟩ := (hp.prime.dvd_finsetProd_iff _).1 hd
    have hqp := Nat.prime_of_mem_primeFactors hq
    rcases hp.dvd_mul.mp h with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hqp).1 (hp.dvd_of_dvd_pow h)
      left
      apply (hp.pow_dvd_iff_le_factorization (by omega : m ≠ 0)).2
      by_contra! small
      rw [show m.factorization p - 1 = 0 by omega, pow_zero] at h
      exact hp.not_dvd_one h
    · exact Or.inr ⟨q, hqp, Nat.dvd_of_mem_primeFactors hq, (mod_one hp hqp).2 h⟩
  · rintro (h | ⟨q, hq, hqm, hres⟩)
    · exact dvd_trans (divides_square_totient hp) (Nat.totient_dvd_of_dvd h)
    · apply dvd_trans _ (Nat.totient_dvd_of_dvd hqm)
      rw [Nat.totient_prime hq]
      exact (mod_one hp hq).1 hres

private theorem least_ap {p : ℕ} (hp : p.Prime) :
    IsLeast {q : ℕ | q.Prime ∧ q % p = 1} (b p) := by
  apply isLeast_csInf
  obtain ⟨q,hq,_,hm⟩ := Nat.exists_prime_gt_modEq_one 0 hp.ne_zero
  exact ⟨q,hq,(show q % p = 1 % p from hm).trans (Nat.mod_eq_of_lt hp.one_lt)⟩

/-- Poonen's formula for every prime, independently of the least-prime conjecture. -/
theorem poonen_min {p : ℕ} (hp : p.Prime) : a p = min (p ^ 2) (b p) := by
  let A := {m : ℕ | 0 < m ∧ p ∣ m.totient}
  have hs : p ^ 2 ∈ A := ⟨pow_pos hp.pos _, divides_square_totient hp⟩
  have h := isLeast_csInf (show A.Nonempty from ⟨_, hs⟩)
  have hi : IsLeast A (a p) := h
  obtain ⟨hb,hbl⟩ := least_ap hp
  obtain ⟨hbp,hbm⟩ := hb
  have hbt : b p ∈ A := ⟨hbp.pos, by rw [Nat.totient_prime hbp]; exact (mod_one hp hbp).1 hbm⟩
  apply Nat.le_antisymm (le_min (hi.2 hs) (hi.2 hbt))
  rcases (dvd_totient_iff hp hi.1.1).1 hi.1.2 with hsq | ⟨q,hq,hd,hmod⟩
  · exact (min_le_left _ _).trans (Nat.le_of_dvd hi.1.1 hsq)
  · exact (min_le_right _ _).trans ((hbl ⟨hq,hmod⟩).trans (Nat.le_of_dvd hi.1.1 hd))

/-- The equality of the sequences is equivalent to a bound on the least prime in the progression. -/
theorem equality_iff {p : ℕ} (hp : p.Prime) : a p = b p ↔ b p ≤ p ^ 2 := by
  rw [poonen_min hp, min_eq_right_iff]

/-- Residue one: the progression 1 modulo p has a prime below p². -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p % 3 = 1 → ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2

/-- Residue two: the same question, excluding the already settled prime 2. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 2 < p → p % 3 = 2 → ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a066674.main := by
  intro h1 h2 p hp
  rw [poonen_min hp, min_eq_right_iff]
  have solve : (∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2) → b p ≤ p ^ 2 := by
    rintro ⟨q,hq,hqmod,hlt⟩
    exact ((least_ap hp).2 ⟨hq,hqmod⟩).trans hlt.le
  apply solve
  by_cases h : p = 2
  · subst p; exact ⟨3, by decide, by decide, by decide⟩
  by_cases h' : p = 3
  · subst p; exact ⟨7, by decide, by decide, by decide⟩
  have hm : p % 3 ≠ 0 := by
    intro hz
    exact h' ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).1 (Nat.dvd_of_mod_eq_zero hz)).symm
  have hpos := hp.two_le
  rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with u | u
  · exact h1 _ hp u
  · exact h2 _ hp (by omega) u

end OMA.R_oeis_a066674_R1
