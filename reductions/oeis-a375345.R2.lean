import OMAStatements.S_oeis_a375345

/-! The initial total is 2n-1. Its least prime factor locates the first
nonunit gcd exactly. Only rows with two successive composite totals
need to be considered in the remaining tail problem. -/

namespace OMA.R_oeis_a375345_R2

open OMA.S_oeis_a375345

/-- Before the first jump all increments are one. At the first jump the
increment is the least prime factor of the initial odd total. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n →
  let t := 2*n-1
  let p := t.minFac
  let j := (p-1)/2
  (t.Prime → b n (n-1) = t) ∧
    (¬t.Prime → j+1 ≤ n-1 ∧ b n (j+1) = n+j+p)

/-- The remaining countdown starts strictly after the first nontrivial
gcd. Its initial and post-jump totals are both composite. -/
def H2 : Prop := ∀ p q : ℕ, (p*q).minFac = p → p.Prime → Odd p → 1 < q → Odd q →
  ¬ (p*q+p-1).Prime →
  let r := (p*q-p)/2-1
  let x := (p*q+p)/2+p
  ((List.range r).foldl (fun z i => z + Nat.gcd z (r-i)) x).Prime

private theorem positive {n : ℕ} (hn : 0 < n) (m : ℕ) : 0 < b n m := by
  induction m with
  | zero => simpa [b] using hn
  | succ m ih => rw [b]; omega

/-- Once the total is prime every remaining transition is a unit step. -/
theorem prime_tail {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n-1)
    (hp : (b n m + (n-1-m)).Prime) : (b n (n-1)).Prime := by
  set P := b n m + (n-1-m) with hP
  have steps : ∀ j : ℕ, m ≤ j → j ≤ n-1 → b n j + (n-1-j) = P := by
    intro j
    induction j with
    | zero =>
      intro he _
      have hz : m=0 := by omega
      exact hz ▸ hP.symm
    | succ j ih =>
      intro hl hu
      by_cases he : m=j+1
      · subst m; rfl
      have hj := ih (by omega) (by omega)
      let r := n-(j+1)
      have hsum : b n j + r=P := by dsimp [r]; omega
      have d := Nat.dvd_add (Nat.gcd_dvd_left (b n j) r) (Nat.gcd_dvd_right (b n j) r)
      rw [hsum] at d
      obtain h | h := (Nat.dvd_prime hp).mp d
      · rw [b]
        change b n j + Nat.gcd (b n j) r + _ = _
        omega
      · have hr : 0 < r := by dsimp [r]; omega
        have dp := Nat.le_of_dvd hr (Nat.gcd_dvd_right (b n j) r)
        have := positive (by omega : 0<n) j
        omega
  have hlast := steps (n-1) hm le_rfl
  simp only [Nat.sub_self, Nat.add_zero] at hlast
  rwa [hlast]

private theorem fold_eq (n m r : ℕ) :
    (List.range r).foldl (fun x i => x+Nat.gcd x (n-(m+i+1))) (b n m) = b n (m+r) := by
  induction r with
  | zero => simp
  | succ r ih => rw [List.range_succ, List.foldl_append, ih]; rfl

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375345.main := by
  intro first tail n hn
  change (b n (n-1)).Prime
  let t := 2*n-1
  let p := t.minFac
  let j := (p-1)/2
  have h := first n hn
  change (t.Prime → b n (n-1)=t) ∧ (¬t.Prime → j+1 ≤ n-1 ∧ b n (j+1)=n+j+p) at h
  by_cases ht : t.Prime
  · exact h.1 ht ▸ ht
  obtain ⟨hm,hx⟩ := h.2 ht
  have htval : t=2*n-1 := rfl
  have t2 : 2 ≤ t := by omega
  have pp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q,hq⟩ := Nat.minFac_dvd t
  change t=p*q at hq
  have oddt : Odd t := by rw [Nat.odd_iff]; omega
  have oddprod : Odd (p*q) := hq ▸ oddt
  obtain ⟨op,oq⟩ := Nat.odd_mul.mp oddprod
  have q2 : 1 < q := by
    by_contra hq1
    have hsmall : q=0 ∨ q=1 := by omega
    rcases hsmall with hz | ho
    · rw [hz, Nat.mul_zero] at hq
      omega
    · rw [ho, Nat.mul_one] at hq
      exact ht (hq ▸ pp)
  have hshape : 2*j+1=p := by obtain ⟨s,hs⟩ := op; dsimp [j]; omega
  have total : b n (j+1)+(n-1-(j+1))=p*q+p-1 := by omega
  by_cases second : (p*q+p-1).Prime
  · exact prime_tail hn hm (total ▸ second)
  have result := tail p q (by rw [←hq]) pp op q2 oq second
  let r := n-1-(j+1)
  have hr : (p*q-p)/2-1 = r := by dsimp [r]; omega
  have hs : (p*q+p)/2+p = b n (j+1) := by omega
  dsimp only at result
  rw [hr, hs] at result
  have fun_eq : (fun z i : ℕ => z+Nat.gcd z (r-i)) =
      (fun z i : ℕ => z+Nat.gcd z (n-(j+1+i+1))) := by
    funext z i
    dsimp [r]
    congr 2
    omega
  rw [fun_eq, fold_eq, show j+1+r=n-1 by dsimp [r]; omega] at result
  exact result

end OMA.R_oeis_a375345_R2
