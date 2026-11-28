import UnitaryExponentSieve

/-!
# Simultaneous gaps between possible unitary-perfect exponents

The fresh-factor argument uses Euler's theorem modulo a small prime times
the denominator of an odd-power quotient. Congruences for the new
progression can consequently be chosen independently of any earlier ones.
-/

namespace KoaOkano.UnitarySquareSieve

private theorem fresh_factor (x B : ℕ) (hx : 2 ≤ x) :
    ∃ r q : ℕ, Odd r ∧ q.Prime ∧ B < q ∧ q ∣ x^r+1 ∧
      ∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ r := by
  let D := x+1
  let F := (D*B).factorial
  let r := 2*F+1
  have posD : 0 < D := Nat.succ_pos x
  have posF : 0 < F := Nat.factorial_pos _
  have odd : Odd r := ⟨F,rfl⟩
  have lower : 2 ≤ r := by dsimp [r]; omega
  have bd : B ≤ D*B := Nat.le_mul_of_pos_left B posD
  have fresh : ∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ r := by
    intro p pr small divides
    have f : p ∣ F := Nat.dvd_factorial pr.pos (small.trans bd)
    exact pr.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right f 2)).mp divides)
  have dvdD : D ∣ x^r+1 := by
    simpa [D] using odd.nat_add_dvd_pow_add_pow x 1
  obtain ⟨v,hv⟩ := dvdD
  have big : x+1 < x^r+1 := by
    have hpow := Nat.pow_lt_pow_right (by omega : 1 < x) (by omega : 1 < r)
    simp only [pow_one] at hpow
    omega
  have vne : v ≠ 1 := by
    rintro rfl
    simp [D] at hv
    omega
  obtain ⟨q,pr,dv⟩ := Nat.exists_prime_and_dvd vne
  have divides : q ∣ x^r+1 := hv ▸ dvd_mul_of_dvd_right dv D
  refine ⟨r,q,odd,pr,?_,divides,fresh⟩
  by_contra! small
  have no : ¬ q ∣ x := by
    intro h
    exact pr.not_dvd_one ((Nat.dvd_add_right (h.trans
      (dvd_pow_self x (by omega : r ≠ 0)))).mp divides)
  have cop : Nat.Coprime x (D*q) := Nat.coprime_mul_iff_right.mpr
    ⟨by simp [D], (pr.coprime_iff_not_dvd.mpr no).symm⟩
  have tpos : 0 < (D*q).totient := Nat.totient_pos.mpr (Nat.mul_pos posD pr.pos)
  have tF : (D*q).totient ∣ F := Nat.dvd_factorial tpos
    ((Nat.totient_le _).trans (Nat.mul_le_mul_left _ small))
  obtain ⟨k,hk⟩ := tF
  have exponent : r=(D*q).totient*(2*k)+1 := by dsimp [r]; rw [hk]; ring
  have euler := ((Nat.ModEq.pow_totient cop).pow (2*k)).mul_right x
  have congr : x^r+1 ≡ D [MOD D*q] := by
    rw [exponent,pow_succ,pow_mul]
    simpa [D] using euler.add_right 1
  rw [hv] at congr
  have one : v ≡ 1 [MOD q] := Nat.ModEq.mul_left_cancel' posD.ne' (by simpa using congr)
  exact pr.not_dvd_one ((one.dvd_iff (dvd_refl q)).mp dv)

/-- Refine an existing progression of starting points to force a square
divisor at one additional offset. All previous congruences persist. -/
private theorem refine_progression (a s base i : ℕ) (hs : 0 < s) (hb : 2 ≤ base)
    (hi : 0 < i) :
    ∃ b t : ℕ, 0 < t ∧ ∀ k : ℕ, (∃ j : ℕ, b+t*k = a+s*j) ∧
      ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q^2 ∣ base^(b+t*k+i)+1 := by
  let e := a+i
  have positive : 0 < e := by dsimp [e]; omega
  have xb : 2 ≤ base^e := by
    have h := Nat.pow_le_pow_right (by omega : 0 < base) (show 1 ≤ e by omega)
    simpa using hb.trans (by simpa using h : base ≤ base^e)
  obtain ⟨r,q,odd,pr,large,root,fresh⟩ := fresh_factor (base^e) (2*s+3) xb
  have cop : (2*s).Coprime (r*q) := by
    apply Nat.coprime_of_dvd
    intro p pp ps pd
    have small := Nat.le_of_dvd (by positivity : 0 < 2*s) ps
    rcases pp.dvd_mul.mp pd with f | f
    · exact fresh p pp (by omega) f
    · have eq := (Nat.prime_dvd_prime_iff_eq pp pr).mp f
      omega
  obtain ⟨w,wa,wb⟩ := Nat.chineseRemainder cop 1 0
  obtain ⟨j,hj⟩ := Nat.modEq_zero_iff_dvd.mp wb
  let d := w/(2*s)
  have wmod : w%(2*s)=1 := by
    change w%(2*s)=1%(2*s) at wa
    simpa [Nat.mod_eq_of_lt (by omega : 1 < 2*s)] using wa
  have decomp : w=1+2*s*d := by
    have remainder := Nat.mod_add_div w (2*s)
    rw [wmod] at remainder
    exact remainder.symm
  have wodd : Odd w := ⟨s*d,by rw [decomp]; ring⟩
  have jodd : Odd j := by rw [hj,Nat.odd_mul] at wodd; exact wodd.2
  refine ⟨a+s*(2*e*d),s*(2*e*r*q),by
    have : 0 < r := odd.pos
    have := pr.pos
    positivity,fun k => ?_⟩
  constructor
  · exact ⟨2*e*d+2*e*r*q*k, by ring⟩
  · refine ⟨q,pr,by omega,?_⟩
    have exponent : a+s*(2*e*d)+s*(2*e*r*q)*k+i = e*r*(q*(j+2*s*k)) := by
      calc
        _ = e*((1+2*s*d)+r*q*(2*s*k)) := by dsimp [e]; ring
        _ = e*r*(q*(j+2*s*k)) := by rw [← decomp,hj]; ring
    have endOdd : Odd (j+2*s*k) := by
      obtain ⟨j0,hj0⟩ := jodd
      exact ⟨j0+s*k,by rw [hj0]; ring⟩
    rw [exponent,pow_mul base (e*r) (q*(j+2*s*k)),pow_mul base e r]
    exact square_from_odd_multiple pr (by omega) root (dvd_mul_right _ _)
      ((pr.odd_of_ne_two (by omega)).mul endOdd)

/-- Any finite collection of bases and positive exponent offsets admits a common
progression of shifts at which every indicated power plus one has a prime
square divisor larger than three. -/
theorem simultaneous_square_intervals (F : Finset (ℕ × ℕ))
    (admissible : ∀ z ∈ F, 2 ≤ z.1 ∧ 0 < z.2) :
    ∃ a s : ℕ, 0 < s ∧ ∀ k : ℕ, ∀ z ∈ F,
      ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q^2 ∣ z.1^(a+s*k+z.2)+1 := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0,1,by decide,by simp⟩
  | @insert z F _ ih =>
    obtain ⟨a,s,hs,old⟩ := ih (fun v hv => admissible v (Finset.mem_insert_of_mem hv))
    obtain ⟨hb,hi⟩ := admissible z (Finset.mem_insert_self ..)
    obtain ⟨b,t,ht,next⟩ := refine_progression a s z.1 z.2 hs hb hi
    refine ⟨b,t,ht,fun k v hv => ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | prev
    · exact (next k).2
    · obtain ⟨j,eqn⟩ := (next k).1
      rw [eqn]
      exact old j v prev

/-- For every length, infinitely many blocks of that length simultaneously
exclude the exponents of two and three for every unitary perfect number
whose only repeated odd prime is three. The starts form an arithmetic
progression of strictly positive common difference. -/
theorem unitary_exponent_gaps (L : ℕ) :
    ∃ a s : ℕ, 0 < s ∧ ∀ k i : ℕ, 1 ≤ i → i ≤ L →
      ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
        (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
        n.factorization 2 ≠ a+s*k+i ∧ n.factorization 3 ≠ a+s*k+i := by
  let F := ({2,3} : Finset ℕ) ×ˢ Finset.Icc 1 L
  have good : ∀ z ∈ F, 2 ≤ z.1 ∧ 0 < z.2 := by
    intro z hz
    obtain ⟨hb,hi⟩ := Finset.mem_product.mp hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hb
    obtain ⟨lo,_⟩ := Finset.mem_Icc.mp hi
    exact ⟨by omega,lo⟩
  obtain ⟨a,s,hs,cert⟩ := simultaneous_square_intervals F good
  refine ⟨a,s,hs,fun k i hlo hhi n hn h3 => ?_⟩
  have inRange : i ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨hlo,hhi⟩
  obtain ⟨q,hq,big,dv⟩ := cert k (2,i) (Finset.mem_product.mpr ⟨by simp,inRange⟩)
  obtain ⟨r,hr,large,dt⟩ := cert k (3,i) (Finset.mem_product.mpr ⟨by simp,inRange⟩)
  constructor
  · intro eqn
    exact (no_square_in_factors hn h3 hq (by omega) (by omega)).1 (by simpa [eqn] using dv)
  · intro eqn
    exact (no_square_in_factors hn h3 hr (by omega) (by omega)).2 (by simpa [eqn] using dt)

end KoaOkano.UnitarySquareSieve
