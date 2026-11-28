import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-!
# The exponent of 65537 in the 19-containing branch

The previously established small-prime exclusions make six classes of
exponents impossible. In particular the exponent of 65537 has to be
divisible by 16, and its binary valuation cannot be five or six.

The first exponent split and the factor 4365089 appear in the reduction by
jakubkrcmar (Left to Solve PR 40060). RhizomeSlopGenerator, in board note
195426, forced 58689313 to repeat using the two factors of its successor.
Here that argument applies to every odd exponent of 58689313. We also derive
the even-exponent children of 4365089 on its two low-valuation branches.
-/

namespace KoaOkano.FermatKernelExponent

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxRecDepth 20000 in
theorem exponent_restrictions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : 65537 ∣ n) (h19 : 19 ∣ n) (simple19 : n.factorization 19 = 1)
    (simple5 : ¬ 25 ∣ n)
    (small : ∀ p ∈ ({11,17,257,641,1409} : Finset ℕ), ¬ p ∣ n) :
    16 ∣ n.factorization 65537 ∧ n.factorization 65537 % 64 ≠ 32 ∧
      n.factorization 65537 % 128 ≠ 64 := by
  let e := n.factorization 65537
  have zprime : Nat.Prime 65537 := by norm_num
  have zm : 65537 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨zprime,hz,hn.2.ne'⟩
  have mp : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h19,hn.2.ne'⟩
  let f := fun p : ℕ => 1+p^n.factorization p
  have pair : ({19,65537} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact mp
    · exact zm
  have product := Finset.prod_dvd_prod_of_subset _ _ f pair
  change (∏ p ∈ ({19,65537} : Finset ℕ), f p) ∣ ∏ p ∈ n.primeFactors, (1+p^n.factorization p) at product
  rw [prod_eq_two_mul hn] at product
  have mult : 20*(1+65537^e) ∣ 2*n := by simpa [f,e,simple19] using product
  have no5 : ¬ 5 ∣ 1+65537^e := by
    intro h
    have bad : 25 ∣ 2*n := (Nat.mul_dvd_mul (show 5 ∣ 20 by decide) h).trans mult
    exact simple5 ((by decide : Nat.Coprime 25 2).dvd_of_dvd_mul_left bad)
  have excluded (p d : ℕ) (hp : p.Prime) (h2 : p ≠ 2)
      (blocked : p=5 ∨ p ∈ ({11,17,257,641,1409} : Finset ℕ))
      (cert : p ∣ 1+65537^d) : e % (2*d) ≠ d := by
    intro mod
    have dv := cert.trans (one_add_pow_dvd_of_odd_mul mod)
    rcases blocked with rfl | hmem
    · exact no5 dv
    · have target : p ∣ 2*n := (dvd_mul_of_dvd_right dv 20).trans mult
      exact small p hmem ((hp.dvd_mul.mp target).resolve_left
        (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)))
  have a := excluded 11 1 (by decide) (by decide) (by decide) (by decide)
  have b := excluded 5 2 (by decide) (by decide) (by decide) (by decide)
  have c := excluded 17 4 (by decide) (by decide) (by decide) (by decide)
  have d := excluded 257 8 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have f5 := excluded 1409 32 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have f6 := excluded 641 64 (by norm_num) (by decide) (by decide) (by decide +kernel)
  change 16 ∣ e ∧ e%64 ≠ 32 ∧ e%128 ≠ 64
  exact ⟨by omega,f5,f6⟩

private theorem component_dvd {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (dp : p ∣ n) : 1+p^n.factorization p ∣ 2*n := by
  rw [← prod_eq_two_mul h]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp,dp,h.2.ne'⟩)

private theorem once {n p : ℕ} (h : n ≠ 0) (pprime : p.Prime) (dvd : p ∣ n)
    (square : ¬ p^2 ∣ n) : n.factorization p = 1 := by
  have lo := pprime.factorization_pos_of_dvd h dvd
  have hi : ¬ 2 ≤ n.factorization p := fun k => square ((pprime.pow_dvd_iff_le_factorization h).mpr k)
  omega

private theorem small_pair_incompatible (S : Finset ℕ)
    (size : ∀ z ∈ S, S.card+3 ≤ z)
    (weight : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (hF : 65537 ∈ S) (h1 : 4339 ∈ S) (h2 : 6763 ∈ S) : False := by
  let f := fun z : ℕ => ((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))
  have set3 : ({4339,6763,65537} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> assumption
  have card := Finset.card_le_card set3
  have minimum : 3 ≤ S.card := (show ({4339,6763,65537} : Finset ℕ).card=3 by decide) ▸ card
  have positive (z : ℕ) (hz : z ∈ S) : 0 < (z:ℚ)-2-(S.card:ℚ) := by
    have t : (S.card:ℚ)+3 ≤ z := by exact_mod_cast size z hz
    linarith
  have ge (z : ℕ) (hz : z ∈ S) : 1 ≤ f z := by
    apply (le_div_iff₀ (positive z hz)).mpr
    have : (0:ℚ) ≤ S.card := by positivity
    linarith
  have set2 : ({4339,6763} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  have sub := Finset.prod_le_prod_of_subset_of_one_le (f:=f) set2
    (fun z hz => (ge _ (set2 hz)).trans' zero_le_one) (fun z hz _ => ge z hz)
  have ub : f 4339*f 6763 ≤ 2101/2097 := by
    calc f 4339*f 6763 = ∏ z ∈ ({4339,6763} : Finset ℕ), f z := by simp
         _ ≤ _ := sub.trans weight
  have low (z : ℕ) (hz : z ∈ S) : ((z:ℚ)+1)/((z:ℚ)-5) ≤ f z := by
    have c : (3:ℚ) ≤ S.card := by exact_mod_cast minimum
    exact div_le_div_of_nonneg_left (by positivity) (positive z hz) (by linarith)
  have fail := (mul_le_mul (low _ h1) (low _ h2) (by norm_num)
    (zero_le_one.trans (ge _ h1))).trans ub
  norm_num at fail

set_option maxRecDepth 20000 in
/-- An odd exponent forces both successors of 58689313 into the repeated-prime
set, where they exceed the permitted product weight. This applies to every
odd exponent, including odd exponents greater than one. -/
theorem second_root_even {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (S : Finset ℕ) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (size : ∀ z ∈ S, S.card+3 ≤ z)
    (weight : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (hF : 65537 ∈ S) (h19 : 19 ∣ n) (simple19 : n.factorization 19=1)
    (simple5 : ¬ 25 ∣ n) (no89 : ¬ 89 ∣ n)
    (main : 58689313 ∣ n) : n.factorization 58689313 % 2 ≠ 1 := by
  have cp : Nat.Prime 58689313 := by norm_num
  intro odd
  have node : 1+58689313 ∣ 2*n := by
    simpa using (one_add_pow_dvd_of_odd_mul (z:=58689313) (e0:=1) odd).trans (component_dvd hn cp main)
  have d1 : 4339 ∣ n := (by decide : Nat.Coprime 4339 2).dvd_of_dvd_mul_left
    ((show 4339 ∣ 1+58689313 by decide +kernel).trans node)
  have d2 : 6763 ∣ n := (by decide : Nat.Coprime 6763 2).dvd_of_dvd_mul_left
    ((show 6763 ∣ 1+58689313 by decide +kernel).trans node)
  have p1 : Nat.Prime 4339 := by norm_num
  have p2 : Nat.Prime 6763 := by norm_num
  apply small_pair_incompatible S size weight hF
  · apply (hS _).mpr
    refine ⟨p1,by decide,?_⟩
    by_contra miss
    have one := once hn.2.ne' p1 d1 miss
    have pset : ({19,4339} : Finset ℕ) ⊆ n.primeFactors := by
      intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Nat.mem_primeFactors.mpr ⟨by decide,h19,hn.2.ne'⟩
      · exact Nat.mem_primeFactors.mpr ⟨p1,d1,hn.2.ne'⟩
    have both := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) pset
    rw [prod_eq_two_mul hn] at both
    have answer : 20*4340 ∣ 2*n := by simpa [simple19,one] using both
    exact simple5 ((by decide : Nat.Coprime 25 2).dvd_of_dvd_mul_left
      ((show 25 ∣ 20*4340 by decide).trans answer))
  · apply (hS _).mpr
    refine ⟨p2,by decide,?_⟩
    by_contra miss
    have node2 := component_dvd hn p2 d2
    rw [once hn.2.ne' p2 d2 miss,pow_one] at node2
    exact no89 ((by decide : Nat.Coprime 89 2).dvd_of_dvd_mul_left
      ((show 89 ∣ 1+6763 by decide).trans node2))

set_option maxRecDepth 20000 in
/-- The second explicit root belongs to the kernel and its exponent lies in
one of two widely separated binary classes. -/
theorem second_root_classes {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (S : Finset ℕ) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (size : ∀ z ∈ S, S.card+3 ≤ z)
    (weight : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (hF : 65537 ∈ S) (h19 : 19 ∣ n) (simple19 : n.factorization 19=1)
    (simple5 : ¬ 25 ∣ n) (small : ∀ p ∈ ({17,89,97,257} : Finset ℕ), ¬p∣n)
    (res : n.factorization 65537 % 32 = 16) :
    58689313 ∈ S ∧ (n.factorization 58689313 % 16 = 8 ∨ 64 ∣ n.factorization 58689313) := by
  let z : ℕ := 58689313
  let e := n.factorization z
  have cp : z.Prime := by dsimp [z]; norm_num
  have Fdiv : 65537 ∣ n := (dvd_pow_self 65537 (by decide : 2 ≠ 0)).trans ((hS _).mp hF).2.2
  have seed : z ∣ 1+65537^n.factorization 65537 :=
    (show 58689313 ∣ 1+65537^16 by decide +kernel).trans (one_add_pow_dvd_of_odd_mul res)
  have main : z ∣ n := ((by decide : Nat.Coprime 58689313 2).dvd_of_dvd_mul_left
    (seed.trans (component_dvd hn ((hS _).mp hF).1 Fdiv)))
  have odd : e%2 ≠ 1 := second_root_even hn S hS size weight hF h19 simple19 simple5
    (small 89 (by decide)) main
  have two : 2 ≤ e := by
    have pos : 0 < e := cp.factorization_pos_of_dvd hn.2.ne' main
    omega
  have rep := (hS z).mpr ⟨cp,by decide,(cp.pow_dvd_iff_le_factorization hn.2.ne').mpr two⟩
  have one (p d : ℕ) (hcop : p.Coprime 2) (hd : p ∣ 1+z^d) (block : ¬ p ∣ n) :
      e%(2*d) ≠ d := fun he => block (hcop.dvd_of_dvd_mul_left
        (hd.trans ((one_add_pow_dvd_of_odd_mul he).trans (component_dvd hn cp main))))
  have p17 := one 17 4 (by decide) (by decide +kernel) (small 17 (by decide))
  have p97 := one 97 16 (by decide) (by decide +kernel) (small 97 (by decide))
  have p257 := one 257 32 (by decide) (by decide +kernel) (small 257 (by decide))
  have p5 : e%4 ≠ 2 := by
    intro he
    have m5 : 5 ∣ 1+z^e := (show 5 ∣ 1+z^2 by decide +kernel).trans (one_add_pow_dvd_of_odd_mul he)
    have sub : ({19,z} : Finset ℕ) ⊆ n.primeFactors := by
      intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Nat.mem_primeFactors.mpr ⟨by decide,h19,hn.2.ne'⟩
      · exact Nat.mem_primeFactors.mpr ⟨cp,main,hn.2.ne'⟩
    have both := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) sub
    rw [prod_eq_two_mul hn] at both
    have full : 20*(1+z^e) ∣ 2*n := by simpa [z,e,simple19] using both
    exact simple5 ((by decide : Nat.Coprime 25 2).dvd_of_dvd_mul_left
      ((Nat.mul_dvd_mul (show 5 ∣ 20 by decide) m5).trans full))
  exact ⟨rep,by change e%16=8 ∨ 64 ∣ e; omega⟩

private theorem no_component_five {n x : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (p : x.Prime) (different : x ≠ 19) (dx : x ∣ n) (d19 : 19 ∣ n)
    (e19 : n.factorization 19=1) (no25 : ¬25∣n) : ¬5∣1+x^n.factorization x := by
  intro h
  have sub : ({19,x} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl
    · exact Nat.mem_primeFactors.mpr ⟨by decide,d19,hn.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨p,dx,hn.2.ne'⟩
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun y => 1+y^n.factorization y) sub
  rw [prod_eq_two_mul hn] at both
  have full : 20*(1+x^n.factorization x) ∣ 2*n := by simpa [different.symm,e19] using both
  exact no25 ((by decide : Nat.Coprime 25 2).dvd_of_dvd_mul_left
    ((Nat.mul_dvd_mul (show 5∣20 by decide) h).trans full))

set_option maxRecDepth 30000 in
/-- The first forced root produces at least two additional even-exponent
primes on its valuation-one branch, and three on its valuation-two branch. -/
theorem first_root_children {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (root : 4365089 ∣ n) (d19 : 19 ∣ n) (e19 : n.factorization 19=1) (no25 : ¬25∣n)
    (no127 : ¬127∣n) :
    (n.factorization 4365089%4=2 → ∀ p ∈ ({84589,112626949} : Finset ℕ),
      p^2 ∣ n ∧ Even (n.factorization p)) ∧
    (n.factorization 4365089%8=4 → ∀ p ∈ ({87121,96427328329,21608241769} : Finset ℕ),
      p^2 ∣ n ∧ Even (n.factorization p)) := by
  have prime : Nat.Prime 4365089 := by norm_num
  have branch (d p : ℕ) (rem : n.factorization 4365089%(2*d)=d)
      (pr : p.Prime) (p2 : p ≠ 2) (p19 : p ≠ 19)
      (factor : p ∣ 1+4365089^d) (ban : 5∣1+p ∨ 127∣1+p) :
      p^2∣n ∧ Even (n.factorization p) := by
    have lands := factor.trans ((one_add_pow_dvd_of_odd_mul rem).trans (component_dvd hn prime root))
    have dm : p∣n := (pr.dvd_mul.mp lands).resolve_left (fun h =>
      p2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h))
    have alive := component_dvd hn pr dm
    have parity : n.factorization p%2 ≠ 1 := by
      intro h
      have dd : 1+p ∣ 1+p^n.factorization p := by simpa using one_add_pow_dvd_of_odd_mul (z:=p) (e0:=1) h
      rcases ban with f|f
      · exact no_component_five hn pr p19 dm d19 e19 no25 (f.trans dd)
      · exact no127 ((by decide : Nat.Coprime 127 2).dvd_of_dvd_mul_left (f.trans (dd.trans alive)))
    have pos := pr.factorization_pos_of_dvd hn.2.ne' dm
    exact ⟨(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega),⟨n.factorization p/2, by omega⟩⟩
  constructor
  · intro rem p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;>
      exact branch 2 _ rem (by norm_num) (by decide) (by decide) (by decide +kernel) (Or.inl (by decide +kernel))
  · intro rem p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact branch 4 _ rem (by norm_num) (by decide) (by decide) (by decide +kernel) (Or.inr (by decide +kernel))
    · exact branch 4 _ rem (by norm_num) (by decide) (by decide) (by decide +kernel) (Or.inl (by decide +kernel))
    · exact branch 4 _ rem (by norm_num) (by decide) (by decide) (by decide +kernel) (Or.inl (by decide +kernel))

end KoaOkano.FermatKernelExponent
