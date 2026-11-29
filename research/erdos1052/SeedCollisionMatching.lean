import Mathlib

/-! Six independent prime divisors in the odd core of the unitary-perfect balance,
when the exponent of 2 is an odd multiple of 630. -/

namespace KoaOkano.SeedCollisionMatching

open Finset

set_option maxRecDepth 8192

private theorem two_power_free {q : ℕ} (hq : q.Prime) (ho : q ≠ 2) (j : ℕ) :
    ¬q ∣ 2 ^ j :=
  fun h => ho ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))

private theorem route {q j c : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (ho : q ≠ 2) (hp : ∀ p ∈ S, p.Prime)
    (h : q ∣ 2 ^ j * c * (∏ p ∈ S, p)) : q ∣ c ∨ q ∈ S := by
  rcases hq.dvd_mul.mp h with hl | hr
  · exact Or.inl ((hq.dvd_mul.mp hl).resolve_left (two_power_free hq ho j))
  · obtain ⟨p, hm, hd⟩ := (hq.prime.dvd_finsetProd_iff id).mp hr
    exact Or.inr (((Nat.prime_dvd_prime_iff_eq hq (hp p hm)).mp hd) ▸ hm)

private theorem square_forces_core {q j c : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (ho : q ≠ 2) (hc : c ≠ 0) (hp : ∀ p ∈ S, p.Prime)
    (h : q ^ 2 ∣ 2 ^ j * c * (∏ p ∈ S, p)) : q ∣ c := by
  by_contra hn
  have hS : ∀ p ∈ S, p ≠ 0 := fun p hm => (hp p hm).ne_zero
  have hprod := Finset.prod_ne_zero_iff.mpr hS
  have cap : (∏ p ∈ S, p).factorization q ≤ 1 := by
    rw [Nat.factorization_prod_apply hS]
    calc
      _ = ∑ p ∈ S, if p = q then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro p hm
        rw [(hp p hm).factorization, Finsupp.single_apply]
      _ ≤ 1 := by by_cases hm : q ∈ S <;> simp [hm]
  have he := (hq.pow_dvd_iff_le_factorization (mul_ne_zero (mul_ne_zero (by positivity) hc) hprod)).mp h
  rw [Nat.factorization_mul (mul_ne_zero (by positivity) hc) hprod,
      Nat.factorization_mul (by positivity) hc, Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (two_power_free hq ho j),
      Nat.factorization_eq_zero_of_not_dvd hn] at he
  omega

/-- Two distinct forced seed primes with a common odd prime divisor of their
successors force at least one of the three primes into the core. -/
theorem collision {z p q j c seed : ℕ} {S : Finset ℕ}
    (hc : c ≠ 0) (hS : ∀ v ∈ S, v.Prime)
    (hs : seed ∣ 2^j * c * (∏ v ∈ S, v))
    (ht : (∏ v ∈ S, (1+v)) ∣ 2^j * c * (∏ v ∈ S, v))
    (hz : z.Prime) (hp : p.Prime) (hq : q.Prime)
    (hz2 : z ≠ 2) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hne : p ≠ q)
    (hps : p ∣ seed) (hqs : q ∣ seed) (hzp : z ∣ 1+p) (hzq : z ∣ 1+q) :
    z ∣ c ∨ p ∣ c ∨ q ∣ c := by
  rcases route hp hp2 hS (hps.trans hs) with h | hm
  · exact Or.inr (Or.inl h)
  rcases route hq hq2 hS (hqs.trans hs) with h | hn
  · exact Or.inr (Or.inr h)
  left
  apply square_forces_core hz hz2 hc hS
  apply dvd_trans _ ht
  rw [pow_two, ← prod_erase_mul S _ hn]
  exact Nat.mul_dvd_mul (hzp.trans (dvd_prod_of_mem (fun v => 1+v) (mem_erase.mpr ⟨hne, hm⟩))) hzq

private def markers : Fin 5 → ℕ := ![3, 7, 11, 19, 31]
private def firsts : Fin 5 → ℕ := ![29, 13, 109, 37, 61]
private def seconds : Fin 5 → ℕ := ![41, 181, 1429, 113, 54001]
private def blocks : Fin 6 → Finset ℕ :=
  Fin.cases {5} fun i => {markers i, firsts i, seconds i}

/-- An odd multiple of 630 in the exponent forces six distinct odd-core
prime factors. The result uses the exact product balance from the problem. -/
theorem six_core_primes {a k c : ℕ} {S : Finset ℕ} (ha : a = 630*k)
    (hk : Odd k) (hc : Odd c) (hS : ∀ p ∈ S, p.Prime)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p)) :
    6 ≤ c.primeFactors.card := by
  have ha0 : 0 < a := by have := hk.pos; omega
  have h2 : ¬2 ∣ c := by obtain ⟨r, hr⟩ := hc; omega
  have hpow : (2:ℕ)^a ≠ 0 := by positivity
  have hb0 := Nat.mul_ne_zero hpow hc.pos.ne'
  have h2b : 2 ∣ 2^a*c := dvd_mul_of_dvd_left (dvd_pow_self _ ha0.ne') c
  have hf := dvd_prod_of_mem (fun p => 1+p^(2^a*c).factorization p)
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2b, hb0⟩)
  have hf2 : (2^a*c).factorization 2 = a := by
    rw [Nat.factorization_mul hpow hc.pos.ne', Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd h2]
    simp [Nat.prime_two.factorization_self]
  rw [hf2, add_comm 1] at hf
  have hper : 2^630+1 ∣ 2^a+1 := by
    rw [ha, pow_mul]
    simpa only [one_pow] using (hk.nat_add_dvd_pow_add_pow (x := 2^630) (y := 1))
  have be := bal
  rw [show 2*(2^a*c) = 2^(a+1)*c by rw [pow_succ]; ring] at be
  have seed : 2^630+1 ∣ 2^(a+1)*c*(∏ p ∈ S, p) := be ▸ dvd_mul_of_dvd_left (hper.trans hf) _
  have succs : (∏ p ∈ S, (1+p)) ∣ 2^(a+1)*c*(∏ p ∈ S, p) := be ▸ dvd_mul_left _ _
  have hit : ∀ i, ∃ v ∈ blocks i, v ∈ c.primeFactors := by
    intro i
    refine Fin.cases ?_ (fun t => ?_) i
    · have h5 := square_forces_core (q:=5) (by decide) (by decide) hc.pos.ne' hS
          ((show 5^2 ∣ 2^630+1 by decide +kernel).trans seed)
      exact ⟨5, by decide, Nat.mem_primeFactors.mpr ⟨by decide,h5,hc.pos.ne'⟩⟩
    · have cert : ∀ t : Fin 5, (markers t).Prime ∧ (firsts t).Prime ∧ (seconds t).Prime ∧
          markers t ≠ 2 ∧ firsts t ≠ 2 ∧ seconds t ≠ 2 ∧ firsts t ≠ seconds t ∧
          firsts t ∣ 2^630+1 ∧ seconds t ∣ 2^630+1 ∧
          markers t ∣ 1+firsts t ∧ markers t ∣ 1+seconds t := by
        intro j
        fin_cases j <;> norm_num [markers, firsts, seconds, Nat.dvd_iff_mod_eq_zero] <;> decide +kernel
      obtain ⟨hz,hp,hq,z2,p2,q2,hne,ps,qs,zp,zq⟩ := cert t
      rcases collision hc.pos.ne' hS seed succs hz hp hq z2 p2 q2 hne ps qs zp zq with h | h | h
      · exact ⟨_, by simp [blocks], Nat.mem_primeFactors.mpr ⟨hz,h,hc.pos.ne'⟩⟩
      · exact ⟨_, by simp [blocks], Nat.mem_primeFactors.mpr ⟨hp,h,hc.pos.ne'⟩⟩
      · exact ⟨_, by simp [blocks], Nat.mem_primeFactors.mpr ⟨hq,h,hc.pos.ne'⟩⟩
  choose f hf hprime using hit
  have disjoint : ∀ i j : Fin 6, i ≠ j → Disjoint (blocks i) (blocks j) := by decide +kernel
  have inj : Function.Injective f := by
    intro i j he
    by_contra hn
    exact Finset.disjoint_left.mp (disjoint i j hn) (hf i) (he ▸ hf j)
  simpa using Finset.card_le_card_of_injOn (s := (univ : Finset (Fin 6))) (t := c.primeFactors)
    f (fun i _ => hprime i) (fun _ _ _ _ h => inj h)

end KoaOkano.SeedCollisionMatching
