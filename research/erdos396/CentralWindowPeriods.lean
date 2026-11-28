import Mathlib

/-!
For a prime p, count the starts a < N for which the exponent of p in
the central binomial coefficient at a+L falls short of the exponent in
the L consecutive integers a+1 through a+L. Given any m and d, set
Q = p^m and B = p^(L*m+1). The theorem `failure_count` bounds that count by
L * (floor((N+L)/Q)+1) + (floor((N+L)/B^d)+1) * (B-1)^d.

If none of the L integers is divisible by Q, their total demand is at most
L*m. A maximal base-B digit of a+L supplies L*m+1 consecutive carries when
doubling. Failure then forces every one of the first d digits to avoid B-1.
The bound holds for finite N and does not require independence of residues.

For earlier divisibility and density results, see Carl Pomerance,
“Divisors of the Middle Binomial Coefficient” (2015). On the Left to Solve
board, @Mapika reported a completed proof of the fixed-window density
hypothesis in note 205567. This file gives the explicit finite count.
-/

namespace KoaOkano.CentralWindowPeriods

open Finset

/-- The top base-B digit recovers the exact residue modulo a product. -/
theorem remainder_product (n b t : ℕ) (hb : 0 < b) (ht : 0 < t) :
    n % (b*t) = n%b + b*((n/b)%t) := by
  have small := Nat.mod_lt n hb
  have small' := Nat.mod_lt (n/b) ht
  have div := Nat.mod_add_div n b
  have div' := Nat.mod_add_div (n/b) t
  have eq : n = n%b + b*((n/b)%t) + (b*t)*(n/b/t) := by
    calc n = n%b + b*(n/b) := div.symm
         _ = n%b + b*((n/b)%t + t*(n/b/t)) := by rw [div']
         _ = _ := by ring
  have bd : n%b + b*((n/b)%t)<b*t := by
    calc n%b + b*((n/b)%t) < b + b*((n/b)%t) := Nat.add_lt_add_right small _
         _ = b*((n/b)%t+1) := by ring
         _ ≤ b*t := Nat.mul_le_mul_left _ small'
  conv_lhs => rw [eq]
  simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bd]

/-- One maximal base-(p^u) digit gives at least u carries when doubling n. -/
theorem block_pays {p n u j : ℕ} (hp : p.Prime)
    (dig : (n / p^(u*j)) % p^u = p^u-1) :
    u ≤ n.centralBinom.factorization p := by
  let T := max (Nat.log p (n+n)) (u*j+u) + 1
  have hi : Nat.log p (n+n) < T := Nat.lt_succ_of_le (le_max_left _ _)
  have kum := Nat.factorization_choose' (n:=n) (k:=n) hp hi
  rw [Nat.centralBinom,two_mul,kum]
  have inc : Finset.Ioc (u*j) (u*j+u) ⊆
      (Finset.Ico 1 T).filter (fun i => p^i ≤ n%p^i+n%p^i) := by
    intro i h
    obtain ⟨lo,up⟩ := Finset.mem_Ioc.mp h
    let l := i-u*j
    have hl : 0<l := by dsimp [l]; omega
    have lu : l ≤ u := by dsimp [l]; omega
    have ei : i=u*j+l := by dsimp [l]; omega
    have dl : p^l ∣ p^u := pow_dvd_pow p lu
    have pl : 1<p^l := one_lt_pow₀ hp.one_lt hl.ne'
    have mcong : (n/p^(u*j)) % p^l = p^l-1 := by
      rw [← Nat.mod_mod_of_dvd _ dl,dig]
      obtain ⟨z,hz⟩ := dl
      have pu : 0<p^u := pow_pos hp.pos _
      have hzpos : 0<z := by
        by_contra! h
        have heq : z = 0 := by omega
        simp [hz,heq] at pu
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hzpos.ne'
      rw [hz, Nat.mul_succ]
      have split : p^l*k+p^l-1 = (p^l-1) + p^l*k := by omega
      rw [split,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,lt_of_le_of_lt up
      (Nat.lt_succ_of_le (le_max_right _ _))⟩,?_⟩
    rw [ei,pow_add,remainder_product _ _ _ (pow_pos hp.pos _) (pow_pos hp.pos _),mcong]
    have enough : p^l ≤ (p^l-1)+(p^l-1) := by omega
    have m := Nat.mul_le_mul_left (p^(u*j)) enough
    rw [Nat.mul_add] at m
    exact m.trans (Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _))
  simpa using Finset.card_le_card inc

/-- Low-digit words that avoid the maximal digit in each base-B block. -/
def survivors (B : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | d+1 => ((survivors B d) ×ˢ Finset.range (B-1)).image (fun z => B*z.1+z.2)

theorem survivors_card (B d : ℕ) : (survivors B d).card ≤ (B-1)^d := by
  induction d with
  | zero => simp [survivors]
  | succ d ih =>
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product,Finset.card_range,pow_succ]
    exact Nat.mul_le_mul_right _ ih

theorem mem_survivors {n B d : ℕ} (hB : 0<B)
    (h : ∀ j<d, (n/B^j)%B ≠ B-1) : n%B^d ∈ survivors B d := by
  induction d generalizing n with
  | zero => simp [survivors,Nat.mod_one]
  | succ d ih =>
    have h0 := h 0 (by omega)
    simp at h0
    have hn := Nat.mod_lt n hB
    have hrec : (n/B)%B^d ∈ survivors B d := by
      apply ih
      intro j hj
      have := h (j+1) (by omega)
      simpa only [Nat.div_div_eq_div_mul,pow_succ',Nat.mul_comm] using this
    unfold survivors
    apply Finset.mem_image.mpr
    refine ⟨((n/B)%B^d,n%B),Finset.mem_product.mpr ⟨hrec, Finset.mem_range.mpr (by omega)⟩,?_⟩
    rw [pow_succ',remainder_product _ _ _ hB (pow_pos hB _)]
    dsimp
    omega

/-- A bound independent of the block position and of the magnitude of n. -/
theorem small_supply_residue {p u d n : ℕ} (hp : p.Prime)
    (h : n.centralBinom.factorization p < u) :
    n%(p^u)^d ∈ survivors (p^u) d := by
  apply mem_survivors (pow_pos hp.pos _)
  intro j _ dig
  rw [← pow_mul] at dig
  exact (not_lt_of_ge (block_pays hp dig)) h

theorem power_gain (b d : ℕ) : (b+d)*b^d ≤ b*(b+1)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h : (b+(d+1))*b ≤ (b+d)*(b+1) := by nlinarith
    calc (b+(d+1))*b^(d+1) = ((b+(d+1))*b)*b^d := by rw [pow_succ]; ring
         _ ≤ ((b+d)*(b+1))*b^d := Nat.mul_le_mul_right _ h
         _ = ((b+d)*b^d)*(b+1) := by ring
         _ ≤ (b*(b+1)^d)*(b+1) := Nat.mul_le_mul_right _ ih
         _ = b*(b+1)^(d+1) := by rw [pow_succ]; ring

theorem residue_count (N P s : ℕ) (A : Finset ℕ) :
    ((range N).filter fun n => (n+s)%P ∈ A).card ≤ ((N+s)/P+1)*A.card := by
  let I := (range N).filter fun n => (n+s)%P ∈ A
  have card := Finset.card_le_card_of_injOn (s:=I) (t:=range ((N+s)/P+1) ×ˢ A)
    (fun n : ℕ => ((n+s)/P,(n+s)%P)) (by
      intro n hn
      obtain ⟨hr,hm⟩ := Finset.mem_filter.mp hn
      have hlt := Finset.mem_range.mp hr
      apply Finset.mem_product.mpr
      exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))),hm⟩)
    (by
      intro x hx y hy eq
      have he := congrArg Prod.fst eq
      have hm := congrArg Prod.snd eq
      dsimp at he hm
      have h := Nat.mod_add_div (x+s) P
      rw [he,hm,Nat.mod_add_div] at h
      omega)
  simpa [I] using card

theorem periodic_small (N P s D : ℕ) (A : Finset ℕ)
    (hcap : 2*D*A.card ≤ P) (size : s+P<N) :
    D*((range N).filter fun n => (n+s)%P ∈ A).card < N := by
  have v := Nat.mul_le_mul_left (2*D) (residue_count N P s A)
  have ag := Nat.mul_le_mul_left ((N+s)/P+1) hcap
  have dv := Nat.div_mul_le_self (N+s) P
  nlinarith only [v,ag,dv,size]

/-- Outside a union of exactly specified prime-power progressions, each of the
    L factors has valuation at most m. -/
theorem demand_bound {a L p m : ℕ} (hp : p.Prime)
    (h : ∀ i : ℕ, 0 < i → i ≤ L → ¬ p ^ m ∣ a + i) :
    ((a+L).descFactorial L).factorization p ≤ L*m := by
  induction L with
  | zero => simp
  | succ L ih =>
    have prev := ih (fun i hi hL => h i hi (Nat.le_succ_of_le hL))
    have last := h (L+1) (by omega) (by omega)
    have pos : a+(L+1) ≠ 0 := by omega
    have lo : (a+(L+1)).factorization p < m := by
      by_contra! contrary
      exact last ((hp.pow_dvd_iff_le_factorization pos).mpr contrary)
    rw [Nat.add_succ] at lo
    have nz : (a+L).descFactorial L ≠ 0 :=
      (Nat.descFactorial_pos.mpr (by omega)).ne'
    rw [Nat.add_succ,Nat.succ_descFactorial_succ,Nat.factorization_mul (by omega) nz,
      Finsupp.add_apply,Nat.succ_mul]
    exact (Nat.add_le_add lo.le prev).trans_eq (Nat.add_comm m (L*m))

/-- An explicit, finite periodic cover of every bad start, with arbitrary
    block depth d. It can be tested without evaluating a central binomial. -/
theorem failure_cover {a L p m d : ℕ} (hp : p.Prime)
    (fail : (a+L).centralBinom.factorization p < ((a+L).descFactorial L).factorization p) :
    (∃ i : ℕ, 0 < i ∧ i ≤ L ∧ p ^ m ∣ a + i) ∨
      (a+L) % (p^(L*m+1))^d ∈ survivors (p^(L*m+1)) d := by
  by_cases cover : ∃ i : ℕ, 0 < i ∧ i ≤ L ∧ p ^ m ∣ a + i
  · exact Or.inl cover
  · push Not at cover
    have lim := demand_bound hp cover
    exact Or.inr (small_supply_residue hp (by omega))

/-- Uniform finite-N count for the periodic cover, with every modulus explicit. -/
theorem failure_count (aN L p m d : ℕ) (hp : p.Prime) :
    ((range aN).filter fun a =>
        (a+L).centralBinom.factorization p < ((a+L).descFactorial L).factorization p).card ≤
      L*((aN+L)/p^m+1) +
      ((aN+L)/(p^(L*m+1))^d+1)*(p^(L*m+1)-1)^d := by
  classical
  let Q := p^m
  let B := p^(L*m+1)
  let large (j : ℕ) := (range aN).filter fun a => (a+(j+1)) % Q ∈ ({0} : Finset ℕ)
  let low := (range aN).filter fun a => (a+L) % B^d ∈ survivors B d
  have cover : ((range aN).filter fun a =>
      (a+L).centralBinom.factorization p < ((a+L).descFactorial L).factorization p) ⊆
      ((range L).biUnion large) ∪ low := by
    intro a ha
    obtain ⟨hN,hf⟩ := mem_filter.mp ha
    rcases failure_cover (m:=m) (d:=d) hp hf with ⟨i,hi,hil,hd⟩ | hs
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      apply mem_union_left
      refine mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),mem_filter.mpr ⟨hN,?_⟩⟩
      simpa [Q] using Nat.mod_eq_zero_of_dvd hd
    · exact mem_union_right _ (mem_filter.mpr ⟨hN,hs⟩)
  have per (j : ℕ) (hj : j ∈ range L) : (large j).card ≤ (aN+L)/Q+1 := by
    have cj := residue_count aN Q (j+1) ({0} : Finset ℕ)
    have hlt := Finset.mem_range.mp hj
    exact (by simpa [large] using cj : (large j).card ≤ (aN+(j+1))/Q+1).trans
      (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1)
  have multi := card_biUnion_le (s:=range L) (t:=large)
  have allLarge : ((range L).biUnion large).card ≤ L*((aN+L)/Q+1) := by
    exact multi.trans ((Finset.sum_le_sum per).trans_eq (by simp))
  have allLow := (residue_count aN (B^d) L (survivors B d)).trans
    (Nat.mul_le_mul_left _ (survivors_card B d))
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add allLarge allLow))

end KoaOkano.CentralWindowPeriods
