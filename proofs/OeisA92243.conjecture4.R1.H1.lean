import OMAReductions.R_OeisA92243_conjecture4_R1

/-! The prime-gap score through the first million indices. The prime-index invariant
and primorial test extend VinnyMo's accepted A092243 conjecture 1 certificate
(PR 1002). A checked lower and upper bound at each transition is retained for
all preceding indices. -/

-- Credit: @KoaOkano
open OeisA92243
namespace PrimeGapMillion

structure State where
  index : ℕ
  last : ℕ
  gap : ℕ
  score : ℤ
  deriving DecidableEq

def next (s : State) (p : ℕ) : State :=
  let gap := p - s.last
  ⟨s.index + 1, p, gap, s.score + ((gap : ℤ) - s.gap).sign⟩

def Valid (b : ℕ) (s : State) : Prop :=
  2 ≤ s.index ∧ Nat.count Nat.Prime b = s.index + 1 ∧
  Nat.nth Nat.Prime s.index = s.last ∧ OeisA92243.primeGap s.index = s.gap ∧ a s.index = s.score

lemma score_succ {i : ℕ} (hi : 2 ≤ i) :
    a (i + 1) = a i + ((OeisA92243.primeGap (i + 1) : ℤ) - OeisA92243.primeGap i).sign := by
  simp only [a, if_neg (show ¬ i + 1 ≤ 1 by omega), if_neg (show ¬ i ≤ 1 by omega)]
  exact Finset.sum_Icc_succ_top (by omega : 2 ≤ i + 1) _

lemma valid_next {b : ℕ} {s : State} (hs : Valid b s) (hp : b.Prime) :
    Valid (b+1) (next s b) := by
  obtain ⟨hi, hc, hl, hg, ha⟩ := hs
  have hn : Nat.nth Nat.Prime (s.index + 1) = b := hc ▸ Nat.nth_count hp
  have hgap : OeisA92243.primeGap (s.index+1) = b - s.last := by simp [OeisA92243.primeGap, hn, hl]
  exact ⟨by dsimp [next]; omega, by simp [next, Nat.count_succ, hc, hp],
    hn, hgap, by simp [next, score_succ hi, hgap, hg, ha]⟩

lemma valid_skip {b : ℕ} {s : State} (hs : Valid b s) (hp : ¬ b.Prime) :
    Valid (b+1) s :=
  ⟨hs.1, by simpa only [Nat.count_succ, if_neg hp, add_zero] using hs.2.1,
    hs.2.2⟩


-- All possible composite scan entries have a prime factor at most 4000.
def sieveProduct : ℕ := 3880296923236642390031130684613452524588886727780664319027347082418733219966244087101295558531559293121299394947611560835694163089195945427062832744292373904387329212065189584655091391380922206501298579624340404074208943892485474076417428630071251667745401779553734071129784664397818507093992093308144488051784694982331627791776066714843158209832803521586677577292951796272695076761923954192593007085781700275331504473845176225341415332396236897779695787731887083843533753942995424846005768303679879228394090791226695439941109590955950110347916979633240721932999592786175161076101745231638532417558333143232593312173455689377621111057575545242799673949001289113712002821870177904862742021616768004726818532762524158559607686977154772380423450801419301571323847939461117821976867327254295967484045225357895700197717663918325892804193926622007441584015317659537897402670285041737960150425137032866175471138343985303653062623809052438250488068067140425404382327096530480022627353383725009787665920913931947297941223442205197531774613204152373247118439022595196902594911277394260963901316020941488532326764081938357649157980534488207736554029752187139400313179907058508773589953849924406841128940672267494371970471991674045883078936750073816391318081584332719372802418655440893778010776605218979929617427665927217007474321165278499292003910489271568365789428412274688413088983324033754562718134407532756612960711201035147001469726640817301739552708562770817823266328412598702082432716222448606970566952919454463325282125277995362069453450577677353923109716293160658606354486646030755892360397157413160186344381219733474295575990084974386644582507097254494924969642983124531582964888190966107876714224170

set_option maxRecDepth 16384 in
lemma product_dvd_fact : sieveProduct ∣ Nat.factorial 4000 :=
  Nat.dvd_of_mod_eq_zero (by rfl)

set_option maxRecDepth 16384 in
lemma small_divisors : ((List.range 4000).all fun i => sieveProduct ^ 12 % (i+1) == 0) = true := by
  decide +kernel

lemma divides_sieve {q : ℕ} (hq : q.Prime) (hle : q ≤ 4000) : q ∣ sieveProduct := by
  have hem : q-1 ∈ List.range 4000 := List.mem_range.mpr (by have := hq.two_le; omega)
  have h := List.all_eq_true.mp small_divisors (q-1) hem
  apply hq.dvd_of_dvd_pow (n := 12)
  apply Nat.dvd_of_mod_eq_zero
  simpa [Nat.sub_add_cancel hq.one_le] using h

def smallTest (n : ℕ) : Bool :=
  if n ≤ 64 then decide n.Prime else Nat.gcd n 126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000 == 1

lemma small_spec (n : ℕ) (hle : n ≤ 4000) : smallTest n = true ↔ n.Prime := by
  unfold smallTest
  split_ifs with h
  · simp
  have hf : Nat.factorial 64 = 126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000 := by rfl
  rw [← hf, beq_iff_eq]
  change n.Coprime (Nat.factorial 64) ↔ n.Prime
  constructor
  · intro hc
    by_contra hnp
    have hm := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hmin := (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp hc
    nlinarith
  · intro hp
    exact hp.coprime_factorial_of_lt (by omega)

def test (n : ℕ) : Bool :=
  if n ≤ 4000 then smallTest n else
    n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && Nat.gcd n sieveProduct == 1

lemma test_spec (n : ℕ) (hn : n < 15485869) : test n = true ↔ n.Prime := by
  unfold test
  split_ifs with hsmall
  · exact small_spec n hsmall
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  constructor
  · intro h
    by_contra hnp
    have hfac := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hbound : n.minFac ≤ 4000 := by nlinarith
    have bad := Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.minFac_dvd n)
      (divides_sieve hp hbound)
    exact bad h.2
  · intro hp
    have hm (q : ℕ) (hq : q.Prime) (hle : q ≤ 4000) : n % q ≠ 0 := by
      intro h
      exact (hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h)).elim
        hq.ne_one (by omega)
    exact ⟨⟨⟨hm 2 (by decide) (by decide), hm 3 (by decide) (by decide)⟩,
      hm 5 (by decide) (by decide)⟩, by
      exact hp.coprime_iff_not_dvd.mpr fun hd => hsmall (hp.dvd_factorial.mp (hd.trans product_dvd_fact))⟩

lemma initial : Valid 6 ⟨2,5,2,1⟩ := by
  refine ⟨by decide, by decide +kernel, Nat.nth_prime_two_eq_five, ?_, OeisA92243.a_2⟩
  simp [OeisA92243.primeGap, Nat.nth_prime_two_eq_five, Nat.nth_prime_one_eq_three]


def Bounds (s : State) : Prop := ∀ j, j ≤ s.index → -303 ≤ a j ∧ a j ≤ 877

def walk : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ → Option State
  | 0, _, i, p, g, z => some ⟨i,p,g,z⟩
  | k+1, b, i, p, g, z =>
    if test b then
      let h := b-p
      let y := z+((h : ℤ)-g).sign
      if -303 ≤ y ∧ y ≤ 877 then walk k (b+2) (i+1) b h y else none
    else walk k (b+2) i p g z

theorem walk_correct (k b : ℕ) (s t : State) (hv : Valid b s) (hb : Bounds s)
    (ho : Odd b) (hlo : 5 ≤ b) (hup : b+2*k ≤ 15485869)
    (hc : walk k b s.index s.last s.gap s.score = some t) : Valid (b+2*k) t ∧ Bounds t := by
  induction k generalizing b s with
  | zero =>
    simp only [walk,Option.some.injEq] at hc
    obtain rfl : s=t := hc
    simpa using And.intro hv hb
  | succ k ih =>
    have heven : ¬ (b+1).Prime := by
      intro h
      obtain ⟨x,hx⟩ := ho
      obtain ⟨y,hy⟩ := h.odd_of_ne_two (by omega)
      omega
    have ho' : Odd (b+2) := by obtain ⟨x,hx⟩ := ho; exact ⟨x+1,by omega⟩
    have he : b+2*(k+1) = b+2+2*k := by omega
    rw [he]
    by_cases h : b.Prime
    · simp only [walk,(test_spec b (by omega)).mpr h,if_true] at hc
      split at hc
      · rename_i hbound
        let u := next s b
        have hu : Valid (b+2) u := valid_skip (valid_next hv h) heven
        have hbound' : Bounds u := by
          intro j hj
          by_cases hj' : j ≤ s.index
          · exact hb j hj'
          · have heq : j=u.index := by change j ≤ s.index+1 at hj; change j=s.index+1;omega
            rw [heq,hu.2.2.2.2]
            exact hbound
        exact ih (b+2) u hu hbound' ho' (by omega) (by omega) hc
      · contradiction
    · have hh : test b = false := Bool.eq_false_iff.mpr (mt (test_spec b (by omega)).mp h)
      simp only [walk,hh,Bool.false_eq_true,if_false] at hc
      exact ih (b+2) s (valid_skip (valid_skip hv h) heven) hb ho' (by omega) (by omega) hc

theorem start : Valid 7 ⟨2,5,2,1⟩ ∧ Bounds ⟨2,5,2,1⟩ := by
  refine ⟨valid_skip initial (by decide),?_⟩
  intro j hj
  change j≤2 at hj
  interval_cases j <;> simp [a_0,a_1,a_2]

theorem advance {k b : ℕ} {s t : State} (h : Valid b s ∧ Bounds s)
    (ho : Odd b) (hlo : 5 ≤ b) (hup : b+2*k ≤ 15485869)
    (hc : walk k b s.index s.last s.gap s.score = some t) : Valid (b+2*k) t ∧ Bounds t :=
  walk_correct k b s t h.1 h.2 ho hlo hup hc

end PrimeGapMillion


/-! A periodically repeated single bit is the divisibility mask of an odd prime. -/
namespace PrimeGapMillion

def periodic (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (periodic q n <<< q) ||| 1

theorem periodic_bit (q n j : ℕ) (hq : 0 < q) :
    (periodic q n).testBit j = true ↔ q ∣ j ∧ j < n*q := by
  induction n generalizing j with
  | zero => simp [periodic]
  | succ n ih =>
    simp only [periodic,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero,ih,Nat.succ_mul]
    constructor
    · rintro (⟨hj,hd,hl⟩ | rfl)
      · have he : j-q+q=j := by omega
        exact ⟨he ▸ dvd_add hd (dvd_refl q),by omega⟩
      · exact ⟨dvd_zero _, by omega⟩
    · rintro ⟨hd,hl⟩
      by_cases hh : j = 0
      · exact Or.inr hh
      · have hj := Nat.le_of_dvd (by omega : 0 < j) hd
        exact Or.inl ⟨hj,Nat.dvd_sub hd (dvd_refl q),by omega⟩

def marking (b : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (q,m)::xs => (m >>> (((b+q)/2)%q)) ||| marking b xs

theorem marking_bit (b j : ℕ) (xs : List (ℕ × ℕ)) :
    (marking b xs).testBit j = true ↔
      ∃ w ∈ xs, w.2.testBit ((((b+w.1)/2)%w.1)+j) = true := by
  induction xs with
  | nil => simp [marking]
  | cons a xs ih =>
    rcases a with ⟨q,m⟩
    simp only [marking,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true,ih,
      List.mem_cons,exists_eq_or_imp]

theorem odd_factor {b q j : ℕ} (hb : Odd b) (hp : q.Prime) (hq : q ≠ 2) :
    q ∣ (((b+q)/2)%q)+j ↔ q ∣ b+2*j := by
  have heven : 2*((b+q)/2) = b+q := by
    obtain ⟨k,hk⟩ := hb
    obtain ⟨t,ht⟩ := hp.odd_of_ne_two hq
    omega
  have he : 2*((b+q)/2+j) = (b+2*j)+q := by omega
  have hadd : q ∣ ((b+q)/2)%q+j ↔ q ∣ (b+q)/2+j := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mod_mod]
    rw [← Nat.add_mod]
  rw [hadd]
  constructor
  · intro h
    have both : q ∣ (b+2*j)+q := he ▸ dvd_mul_of_dvd_right h 2
    simpa using Nat.dvd_sub both (dvd_refl q)
  · intro h
    have hsq : q ∣ 2*((b+q)/2+j) := he ▸ dvd_add h (dvd_refl q)
    exact (hp.dvd_mul.mp hsq).resolve_left (fun hh => hq ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh))

end PrimeGapMillion

namespace PrimeGapMillion

/-! The doubling-mask lemma is from Neal Patel (MIT), as adapted by @Dolcruz
in the accepted A238902 certificate.

MIT License

  Copyright (c) 2026 Neal Patel

  Permission is hereby granted, free of charge, to any person obtaining a copy
  of this software and associated documentation files (the 'Software'), to deal
  in the Software without restriction, including without limitation the rights
  to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is
  furnished to do so, subject to the following conditions:

  The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.

  THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
  IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
  FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
  AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
  LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
  OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
  SOFTWARE.
-/

/-- `m ||| (m <<< s)`. -/
def dbl (s m : ℕ) : ℕ := m ||| (m <<< s)

/-- The bitmask of the multiples of `d` below `d * 2 ^ t`, built by doubling. -/
def multMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => dbl (d * 2 ^ t) (multMask d t)

theorem testBit_multMask {d : ℕ} (hd : 0 < d) (t i : ℕ) :
    (multMask d t).testBit i = true ↔ d ∣ i ∧ i < d * 2 ^ t := by
  induction t generalizing i with
  | zero =>
    rw [multMask, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, mul_one]
    constructor
    · rintro rfl
      exact ⟨dvd_zero d, hd⟩
    · rintro ⟨hdvd, hlt⟩
      exact Nat.eq_zero_of_dvd_of_lt hdvd hlt
  | succ t ih =>
    rw [multMask, dbl, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_iff, ih, ih]
    have hs : d ∣ d * 2 ^ t := dvd_mul_right d _
    have hpow : d * 2 ^ (t + 1) = d * 2 ^ t + d * 2 ^ t := by ring
    rw [hpow]
    constructor
    · rintro (⟨hdvd, hlt⟩ | ⟨hle, hdvd, hlt⟩)
      · exact ⟨hdvd, by omega⟩
      · refine ⟨?_, by omega⟩
        have h := Nat.dvd_add hdvd hs
        rwa [Nat.sub_add_cancel hle] at h
    · rintro ⟨hdvd, hlt⟩
      by_cases hle : d * 2 ^ t ≤ i
      · right
        exact ⟨hle, Nat.dvd_sub hdvd hs, by omega⟩
      · left
        exact ⟨hdvd, by omega⟩


def fastMask (q : ℕ) := multMask q (Nat.size (12192/q))

def good (w : ℕ × ℕ) : Bool :=
  decide w.1.Prime && decide (w.1 ≠ 2) && decide (w.1 ≤ 4000) &&
    (w.2 == fastMask w.1)

theorem in_prod {q : ℕ} (hq : q.Prime) (xs : List (ℕ × ℕ))
    (hall : xs.all good = true) (hd : q ∣ (xs.map Prod.fst).prod) : ∃ w ∈ xs, w.1=q := by
  induction xs with
  | nil => simp [hq.not_dvd_one] at hd
  | cons w xs ih =>
    simp only [List.map_cons,List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have hgood := List.all_eq_true.mp hall w List.mem_cons_self
      simp only [good,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hgood
      exact ⟨w,List.mem_cons_self,((Nat.prime_dvd_prime_iff_eq hq hgood.1.1.1).mp h).symm⟩
    · simp only [List.all_cons,Bool.and_eq_true] at hall
      have ht : xs.all good = true := hall.2
      obtain ⟨u,hu,he⟩ := ih ht h
      exact ⟨u,List.mem_cons_of_mem _ hu,he⟩

theorem mark_correct (xs : List (ℕ × ℕ)) (hgood : xs.all good = true)
    (hprod : 2 * (xs.map Prod.fst).prod = sieveProduct) (b j : ℕ)
    (hb : Odd b) (hlo : 4000 < b) (hj : j < 8192) (hup : b+2*j < 15485869) :
    (marking b xs).testBit j = true ↔ ¬ (b+2*j).Prime := by
  have infos (w : ℕ × ℕ) (hm : w ∈ xs) :
      (w.1.Prime ∧ w.1 ≠ 2 ∧ w.1 ≤ 4000) ∧ w.2 = fastMask w.1 := by
    have := List.all_eq_true.mp hgood w hm
    simpa only [good,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] using this
  have bits (w : ℕ × ℕ) (hm : w ∈ xs) :
      w.2.testBit (((b+w.1)/2)%w.1+j) = true ↔ w.1 ∣ b+2*j := by
    obtain ⟨⟨hp,hodd,hle⟩,hc⟩ := infos w hm
    rw [hc,fastMask,testBit_multMask hp.pos]
    have ha := Nat.mod_lt ((b+w.1)/2) hp.pos
    have hl := Nat.lt_mul_div_succ 12192 hp.pos
    have greater := Nat.mul_le_mul_left w.1 (Nat.succ_le_of_lt (Nat.lt_size_self (12192/w.1)))
    have ht := lt_of_lt_of_le hl greater
    rw [and_iff_left (by omega),odd_factor hb hp hodd]
  rw [marking_bit]
  constructor
  · rintro ⟨w,hw,hbit⟩ hp
    have hh := (bits w hw).mp hbit
    rcases hp.eq_one_or_self_of_dvd w.1 hh with h | h
    · exact (infos w hw).1.1.ne_one h
    · have := (infos w hw).1.2.2;omega
  · intro hn
    let q := (b+2*j).minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hbound : q ≤ 4000 := by
      have hh := Nat.minFac_sq_le_self (by omega : 0<b+2*j) hn
      change q^2 ≤ b+2*j at hh
      nlinarith
    have hd : q ∣ b+2*j := Nat.minFac_dvd _
    have hne : q ≠ 2 := by
      rintro hh
      obtain ⟨z,hz⟩ := hb
      rw [hh] at hd
      omega
    have hdd := divides_sieve hq hbound
    rw [← hprod] at hdd
    have hds := (hq.dvd_mul.mp hdd).resolve_left (fun ha => hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ha))
    obtain ⟨w,hw,he⟩ := in_prod hq xs hgood hds
    exact ⟨w,hw,(bits w hw).mpr (he ▸ hd)⟩

def bitmapWalk : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ → Option State
  | 0, _, _, i, p, g, z => some ⟨i,p,g,z⟩
  | k+1, b, m, i, p, g, z =>
    if m%2 = 0 then
      let h := b-p
      let y := z+((h : ℤ)-g).sign
      if -303 ≤ y ∧ y ≤ 877 then bitmapWalk k (b+2) (m/2) (i+1) b h y else none
    else bitmapWalk k (b+2) (m/2) i p g z

theorem bitmap_eq (k b m : ℕ) (i p g : ℕ) (z : ℤ) (hup : b+2*k ≤ 15485869)
    (hbits : ∀ j < k, m.testBit j = true ↔ ¬ (b+2*j).Prime) :
    bitmapWalk k b m i p g z = walk k b i p g z := by
  induction k generalizing b m i p g z with
  | zero => rfl
  | succ k ih =>
    have hb : m%2=0 ↔ (b : ℕ).Prime := by
      have e := hbits 0 (by omega)
      simp only [Nat.mul_zero,Nat.add_zero,← Nat.mod_two_eq_one_iff_testBit_zero] at e
      by_cases h : b.Prime <;> simp [h] at e ⊢ <;> omega
    have htail : ∀ j < k, (m/2).testBit j = true ↔ ¬ (b+2+2*j).Prime := by
      intro j hj
      have e := hbits (1+j) (by omega)
      rw [show b+2*(1+j)=b+2+2*j by omega] at e
      simpa only [← Nat.testBit_shiftRight, Nat.shiftRight_one] using e
    simp only [bitmapWalk,walk]
    by_cases hp : b.Prime
    · simp only [hb.mpr hp,if_true,(test_spec b (by omega)).mpr hp]
      split <;> first | exact ih _ _ _ _ _ _ (by omega) htail | rfl
    · have hfalse : test b=false := Bool.eq_false_iff.mpr (mt (test_spec b (by omega)).mp hp)
      have hm : ¬ m%2=0 := fun hn => hp (hb.mp hn)
      simp only [hm,if_false,hfalse,Bool.false_eq_true]
      exact ih _ _ _ _ _ _ (by omega) htail

end PrimeGapMillion

namespace PrimeGapMillion

def lowRun (v : ℕ) : ℕ := Nat.log2 (v ^^^ (v+1))

private theorem byteFacts :
    ∀ u : Fin 256, lowRun u.val ≤ 8 ∧
      (∀ j : Fin 8, j.val < lowRun u.val → u.val.testBit j.val=true) ∧
      (lowRun u.val < 8 → u.val.testBit (lowRun u.val)=false) := by decide +kernel

theorem runBits (m : ℕ) : let r := lowRun (m%256); r ≤ 8 ∧
    (∀ j < r, m.testBit j = true) ∧ (r < 8 → m.testBit r=false) := by
  let u : Fin 256 := ⟨m%256,Nat.mod_lt _ (by decide)⟩
  obtain ⟨hl,hj,hz⟩ := byteFacts u
  have bit (j : ℕ) (hle : j<8) : u.val.testBit j=m.testBit j := by
    change (m%2^8).testBit j=m.testBit j
    rw [Nat.testBit_mod_two_pow]
    simp [hle]
  refine ⟨hl,?_,?_⟩
  · intro j hit
    have jlt : j<8 := lt_of_lt_of_le hit hl
    rw [← bit j jlt]
    exact hj ⟨j,jlt⟩ hit
  · intro hit
    rw [← bit _ hit]
    exact hz hit

theorem bitmap_skip (r k b m i p g : ℕ) (z : ℤ)
    (h : ∀ j < r, m.testBit j = true) :
    bitmapWalk (r+k) b m i p g z =
      bitmapWalk k (b+2*r) (m >>> r) i p g z := by
  induction r generalizing b m with
  | zero => simp
  | succ r ih =>
    have hh := h 0 (by omega)
    have odd : m%2 ≠ 0 := by rw [← Nat.mod_two_eq_one_iff_testBit_zero] at hh;omega
    have ht : ∀ j<r,(m/2).testBit j=true := by
      intro j hj
      have h' := h (1+j) (by omega)
      simpa only [← Nat.testBit_shiftRight,Nat.shiftRight_one] using h'
    rw [show r+1+k=r+k+1 by omega,bitmapWalk,if_neg odd,ih (b+2) (m/2) ht]
    congr 1
    · omega
    · rw [← Nat.shiftRight_one, ← Nat.shiftRight_add]
      congr 1 <;> omega

def jump : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ → Option State
  | 0, k, _, _, i, p, g, z => if k=0 then some ⟨i,p,g,z⟩ else none
  | fuel+1, k, b, m, i, p, g, z =>
    let r := lowRun (m%256)
    if k≤r then some ⟨i,p,g,z⟩
    else if r=8 then jump fuel (k-r) (b+2*r) (m >>> r) i p g z
    else
      let q := b+2*r
      let h := q-p
      let y := z+((h : ℤ)-g).sign
      if -303 ≤ y ∧ y ≤ 877 then jump fuel (k-r-1) (q+2) (m >>> (r+1)) (i+1) q h y else none

theorem jump_sound (fuel k b m i p g : ℕ) (z : ℤ) (t : State)
    (h : jump fuel k b m i p g z = some t) : bitmapWalk k b m i p g z=some t := by
  induction fuel generalizing k b m i p g z with
  | zero =>
    simp only [jump] at h
    split at h
    · rename_i hk;subst k;exact h
    · contradiction
  | succ fuel ih =>
    let r := lowRun (m%256)
    obtain ⟨hl,hr,hend⟩ := runBits m
    change r≤8 at hl
    change ∀ j<r, m.testBit j=true at hr
    change r<8 → m.testBit r=false at hend
    change (if k ≤ r then some ⟨i,p,g,z⟩
      else if r=8 then jump fuel (k-r) (b+2*r) (m >>> r) i p g z
      else if -303 ≤ z + (((b+2*r-p : ℕ) : ℤ)-g).sign ∧ z + (((b+2*r-p : ℕ) : ℤ)-g).sign ≤ 877
      then jump fuel (k-r-1) (b+2*r+2) (m >>> (r+1)) (i+1) (b+2*r) (b+2*r-p)
        (z + (((b+2*r-p : ℕ) : ℤ)-g).sign) else none) = some t at h
    split at h
    · rename_i hk
      have hh := bitmap_skip k 0 b m i p g z fun j hj => hr j (lt_of_lt_of_le hj hk)
      simpa [bitmapWalk] using hh.trans h
    · rename_i hk
      have hs := bitmap_skip r (k-r) b m i p g z hr
      rw [show r+(k-r)=k by omega] at hs
      rw [hs]
      split at h
      · exact ih _ _ _ _ _ _ _ h
      · rename_i h8
        have hz := hend (by omega)
        have hbit : (m >>> r) % 2=0 := by
          have eq : (m >>> r).testBit 0=false := by simpa only [Nat.testBit_shiftRight,Nat.add_zero] using hz
          by_contra hn
          have h1 : (m >>> r)%2=1 := by omega
          rw [Nat.mod_two_eq_one_iff_testBit_zero] at h1
          simp [h1] at eq
        rw [show k-r=(k-r-1)+1 by omega, bitmapWalk, if_pos hbit]
        have hs2 : (m >>> r)/2=m >>> (r+1) := by rw [← Nat.shiftRight_one,← Nat.shiftRight_add]
        rw [hs2]
        split at h <;> first | contradiction | skip
        rename_i hbd
        rw [if_pos hbd]
        exact ih _ _ _ _ _ _ _ h

end PrimeGapMillion

namespace PrimeGapMillion

def shortMultiple : ℕ := 1182266884102822267511361600


def shortTest (p : ℕ) : Bool :=
  if p ≤ 64 then decide p.Prime else
    decide (p < 4096) && (Nat.gcd p shortMultiple == 1)

set_option maxRecDepth 70000 in
set_option maxHeartbeats 10000000 in
private theorem short_checked :
    ((List.range 64).all fun i => shortMultiple%(i+1)==0)=true := by decide +kernel

theorem short_sound (p : ℕ) (h : shortTest p=true) : p.Prime := by
  unfold shortTest at h
  split at h
  · simpa using h
  · rename_i hlarge
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    by_contra hc
    let q := p.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega : p ≠ 1)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hc
    change q^2 ≤ p at hs
    have bound : q ≤ 64 := by nlinarith [h.1]
    have hq0 := hq.pos
    have hmem : q-1 ∈ List.range 64 := List.mem_range.mpr (by omega)
    have div := List.all_eq_true.mp short_checked (q-1) hmem
    have dq : q ∣ shortMultiple := Nat.dvd_of_mod_eq_zero (by simpa [Nat.sub_add_cancel hq0] using div)
    have bad := Nat.dvd_gcd (Nat.minFac_dvd p) dq
    exact hq.not_dvd_one (h.2 ▸ bad)



def primeList : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989]

def primeMasks : List (ℕ × ℕ) := primeList.map fun q => (q,fastMask q)

set_option maxRecDepth 12000 in
private theorem known_entries :
    primeList.all (fun q => shortTest q && decide (q≠2 ∧ q≤4000))=true := by decide +kernel

private theorem checkedMasks : primeMasks.all good=true := by
  apply List.all_eq_true.mpr
  intro w hw
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hw
  have hh := List.all_eq_true.mp known_entries q hq
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  simpa only [good,Bool.and_eq_true,decide_eq_true_eq,beq_self_eq_true,and_true,and_assoc] using
    And.intro (short_sound q hh.1) hh.2

set_option maxRecDepth 12000 in
private theorem productValue : 2*primeList.prod=sieveProduct := by decide +kernel

private theorem checkedProduct : 2*(primeMasks.map Prod.fst).prod=sieveProduct := by
  simpa [primeMasks,List.map_map,Function.comp_def] using productValue

theorem useSegment {b k : ℕ} {s t : State} (hs : Valid b s ∧ Bounds s)
    (hk : k ≤ 8192) (hb : Odd b) (hlo : 4000 < b) (hup : b+2*k ≤ 15485869)
    (hc : jump k k b (marking b primeMasks) s.index s.last s.gap s.score = some t) :
    Valid (b+2*k) t ∧ Bounds t := by
  apply advance hs hb (by omega) hup
  rw [← bitmap_eq k b (marking b primeMasks) _ _ _ _ hup]
  · exact jump_sound _ _ _ _ _ _ _ _ _ hc
  · intro j hj
    apply mark_correct primeMasks checkedMasks checkedProduct b j hb hlo <;> omega

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece1 : Valid 4103 ⟨564,4099,6,17⟩ ∧ Bounds ⟨564,4099,6,17⟩ := by
  refine advance (k := 2048) start ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece2 : Valid 20487 ⟨2312,20483,4,32⟩ ∧ Bounds ⟨2312,20483,4,32⟩ := by
  refine useSegment (k := 8192) piece1 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece3 : Valid 36871 ⟨3907,36857,10,49⟩ ∧ Bounds ⟨3907,36857,10,49⟩ := by
  refine useSegment (k := 8192) piece2 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece4 : Valid 53255 ⟨5431,53239,6,36⟩ ∧ Bounds ⟨5431,53239,6,36⟩ := by
  refine useSegment (k := 8192) piece3 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece5 : Valid 69639 ⟨6905,69623,30,43⟩ ∧ Bounds ⟨6905,69623,30,43⟩ := by
  refine useSegment (k := 8192) piece4 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece6 : Valid 86023 ⟨8363,86017,6,53⟩ ∧ Bounds ⟨8363,86017,6,53⟩ := by
  refine useSegment (k := 8192) piece5 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece7 : Valid 102407 ⟨9804,102397,30,65⟩ ∧ Bounds ⟨9804,102397,30,65⟩ := by
  refine useSegment (k := 8192) piece6 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece8 : Valid 118791 ⟨11196,118787,30,53⟩ ∧ Bounds ⟨11196,118787,30,53⟩ := by
  refine useSegment (k := 8192) piece7 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece9 : Valid 135175 ⟨12589,135173,22,70⟩ ∧ Bounds ⟨12589,135173,22,70⟩ := by
  refine useSegment (k := 8192) piece8 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece10 : Valid 151559 ⟨13982,151553,4,66⟩ ∧ Bounds ⟨13982,151553,4,66⟩ := by
  refine useSegment (k := 8192) piece9 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece11 : Valid 167943 ⟨15333,167917,6,82⟩ ∧ Bounds ⟨15333,167917,6,82⟩ := by
  refine useSegment (k := 8192) piece10 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece12 : Valid 184327 ⟨16690,184321,12,59⟩ ∧ Bounds ⟨16690,184321,12,59⟩ := by
  refine useSegment (k := 8192) piece11 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece13 : Valid 200711 ⟨18037,200699,10,69⟩ ∧ Bounds ⟨18037,200699,10,69⟩ := by
  refine useSegment (k := 8192) piece12 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece14 : Valid 217095 ⟨19369,217081,12,55⟩ ∧ Bounds ⟨19369,217081,12,55⟩ := by
  refine useSegment (k := 8192) piece13 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece15 : Valid 233479 ⟨20709,233477,40,48⟩ ∧ Bounds ⟨20709,233477,40,48⟩ := by
  refine useSegment (k := 8192) piece14 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece16 : Valid 249863 ⟨22032,249859,2,20⟩ ∧ Bounds ⟨22032,249859,2,20⟩ := by
  refine useSegment (k := 8192) piece15 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece17 : Valid 266247 ⟨23331,266239,18,45⟩ ∧ Bounds ⟨23331,266239,18,45⟩ := by
  refine useSegment (k := 8192) piece16 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece18 : Valid 282631 ⟨24650,282617,18,27⟩ ∧ Bounds ⟨24650,282617,18,27⟩ := by
  refine useSegment (k := 8192) piece17 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece19 : Valid 299015 ⟨25919,299011,12,38⟩ ∧ Bounds ⟨25919,299011,12,38⟩ := by
  refine useSegment (k := 8192) piece18 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece20 : Valid 315399 ⟨27222,315389,12,41⟩ ∧ Bounds ⟨27222,315389,12,41⟩ := by
  refine useSegment (k := 8192) piece19 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece21 : Valid 331783 ⟨28547,331781,4,51⟩ ∧ Bounds ⟨28547,331781,4,51⟩ := by
  refine useSegment (k := 8192) piece20 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece22 : Valid 348167 ⟨29828,348163,14,16⟩ ∧ Bounds ⟨29828,348163,14,16⟩ := by
  refine useSegment (k := 8192) piece21 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece23 : Valid 364551 ⟨31106,364543,2,33⟩ ∧ Bounds ⟨31106,364543,2,33⟩ := by
  refine useSegment (k := 8192) piece22 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece24 : Valid 380935 ⟨32366,380929,12,41⟩ ∧ Bounds ⟨32366,380929,12,41⟩ := by
  refine useSegment (k := 8192) piece23 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece25 : Valid 397319 ⟨33646,397303,2,34⟩ ∧ Bounds ⟨33646,397303,2,34⟩ := by
  refine useSegment (k := 8192) piece24 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece26 : Valid 413703 ⟨34890,413689,6,42⟩ ∧ Bounds ⟨34890,413689,6,42⟩ := by
  refine useSegment (k := 8192) piece25 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece27 : Valid 430087 ⟨36168,430081,20,23⟩ ∧ Bounds ⟨36168,430081,20,23⟩ := by
  refine useSegment (k := 8192) piece26 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece28 : Valid 446471 ⟨37449,446461,14,30⟩ ∧ Bounds ⟨37449,446461,14,30⟩ := by
  refine useSegment (k := 8192) piece27 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece29 : Valid 462855 ⟨38666,462851,10,33⟩ ∧ Bounds ⟨38666,462851,10,33⟩ := by
  refine useSegment (k := 8192) piece28 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece30 : Valid 479239 ⟨39948,479231,10,17⟩ ∧ Bounds ⟨39948,479231,10,17⟩ := by
  refine useSegment (k := 8192) piece29 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece31 : Valid 495623 ⟨41203,495619,2,1⟩ ∧ Bounds ⟨41203,495619,2,1⟩ := by
  refine useSegment (k := 8192) piece30 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece32 : Valid 512007 ⟨42444,511997,6,-8⟩ ∧ Bounds ⟨42444,511997,6,-8⟩ := by
  refine useSegment (k := 8192) piece31 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece33 : Valid 528391 ⟨43702,528383,10,22⟩ ∧ Bounds ⟨43702,528383,10,22⟩ := by
  refine useSegment (k := 8192) piece32 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece34 : Valid 544775 ⟨44930,544771,12,13⟩ ∧ Bounds ⟨44930,544771,12,13⟩ := by
  refine useSegment (k := 8192) piece33 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece35 : Valid 561159 ⟨46169,561109,6,24⟩ ∧ Bounds ⟨46169,561109,6,24⟩ := by
  refine useSegment (k := 8192) piece34 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece36 : Valid 577543 ⟨47401,577537,6,24⟩ ∧ Bounds ⟨47401,577537,6,24⟩ := by
  refine useSegment (k := 8192) piece35 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece37 : Valid 593927 ⟨48639,593903,4,57⟩ ∧ Bounds ⟨48639,593903,4,57⟩ := by
  refine useSegment (k := 8192) piece36 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece38 : Valid 610311 ⟨49877,610301,12,57⟩ ∧ Bounds ⟨49877,610301,12,57⟩ := by
  refine useSegment (k := 8192) piece37 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece39 : Valid 626695 ⟨51101,626693,6,65⟩ ∧ Bounds ⟨51101,626693,6,65⟩ := by
  refine useSegment (k := 8192) piece38 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece40 : Valid 643079 ⟨52297,643073,12,56⟩ ∧ Bounds ⟨52297,643073,12,56⟩ := by
  refine useSegment (k := 8192) piece39 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece41 : Valid 659463 ⟨53519,659453,16,49⟩ ∧ Bounds ⟨53519,659453,16,49⟩ := by
  refine useSegment (k := 8192) piece40 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece42 : Valid 675847 ⟨54748,675841,2,46⟩ ∧ Bounds ⟨54748,675841,2,46⟩ := by
  refine useSegment (k := 8192) piece41 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece43 : Valid 692231 ⟨55968,692221,30,47⟩ ∧ Bounds ⟨55968,692221,30,47⟩ := by
  refine useSegment (k := 8192) piece42 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece44 : Valid 708615 ⟨57204,708601,2,49⟩ ∧ Bounds ⟨57204,708601,2,49⟩ := by
  refine useSegment (k := 8192) piece43 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece45 : Valid 724999 ⟨58417,724993,2,62⟩ ∧ Bounds ⟨58417,724993,2,62⟩ := by
  refine useSegment (k := 8192) piece44 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece46 : Valid 741383 ⟨59626,741373,26,50⟩ ∧ Bounds ⟨59626,741373,26,50⟩ := by
  refine useSegment (k := 8192) piece45 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece47 : Valid 757767 ⟨60807,757763,10,16⟩ ∧ Bounds ⟨60807,757763,10,16⟩ := by
  refine useSegment (k := 8192) piece46 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece48 : Valid 774151 ⟨62044,774149,6,19⟩ ∧ Bounds ⟨62044,774149,6,19⟩ := by
  refine useSegment (k := 8192) piece47 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece49 : Valid 790535 ⟨63247,790529,6,57⟩ ∧ Bounds ⟨63247,790529,6,57⟩ := by
  refine useSegment (k := 8192) piece48 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece50 : Valid 806919 ⟨64459,806917,14,58⟩ ∧ Bounds ⟨64459,806917,14,58⟩ := by
  refine useSegment (k := 8192) piece49 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece51 : Valid 823303 ⟨65667,823283,12,43⟩ ∧ Bounds ⟨65667,823283,12,43⟩ := by
  refine useSegment (k := 8192) piece50 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece52 : Valid 839687 ⟨66866,839669,16,37⟩ ∧ Bounds ⟨66866,839669,16,37⟩ := by
  refine useSegment (k := 8192) piece51 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece53 : Valid 856071 ⟨68051,856061,4,55⟩ ∧ Bounds ⟨68051,856061,4,55⟩ := by
  refine useSegment (k := 8192) piece52 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece54 : Valid 872455 ⟨69274,872453,12,79⟩ ∧ Bounds ⟨69274,872453,12,79⟩ := by
  refine useSegment (k := 8192) piece53 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece55 : Valid 888839 ⟨70473,888827,18,75⟩ ∧ Bounds ⟨70473,888827,18,75⟩ := by
  refine useSegment (k := 8192) piece54 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece56 : Valid 905223 ⟨71653,905213,4,85⟩ ∧ Bounds ⟨71653,905213,4,85⟩ := by
  refine useSegment (k := 8192) piece55 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece57 : Valid 921607 ⟨72848,921601,12,91⟩ ∧ Bounds ⟨72848,921601,12,91⟩ := by
  refine useSegment (k := 8192) piece56 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece58 : Valid 937991 ⟨74045,937969,20,71⟩ ∧ Bounds ⟨74045,937969,20,71⟩ := by
  refine useSegment (k := 8192) piece57 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece59 : Valid 954375 ⟨75223,954367,44,73⟩ ∧ Bounds ⟨75223,954367,44,73⟩ := by
  refine useSegment (k := 8192) piece58 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece60 : Valid 970759 ⟨76400,970747,26,64⟩ ∧ Bounds ⟨76400,970747,26,64⟩ := by
  refine useSegment (k := 8192) piece59 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece61 : Valid 987143 ⟨77583,987127,26,71⟩ ∧ Bounds ⟨77583,987127,26,71⟩ := by
  refine useSegment (k := 8192) piece60 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece62 : Valid 1003527 ⟨78768,1003517,10,55⟩ ∧ Bounds ⟨78768,1003517,10,55⟩ := by
  refine useSegment (k := 8192) piece61 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece63 : Valid 1019911 ⟨79967,1019903,4,81⟩ ∧ Bounds ⟨79967,1019903,4,81⟩ := by
  refine useSegment (k := 8192) piece62 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece64 : Valid 1036295 ⟨81150,1036291,20,83⟩ ∧ Bounds ⟨81150,1036291,20,83⟩ := by
  refine useSegment (k := 8192) piece63 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece65 : Valid 1052679 ⟨82313,1052663,34,76⟩ ∧ Bounds ⟨82313,1052663,34,76⟩ := by
  refine useSegment (k := 8192) piece64 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece66 : Valid 1069063 ⟨83477,1069051,8,84⟩ ∧ Bounds ⟨83477,1069051,8,84⟩ := by
  refine useSegment (k := 8192) piece65 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece67 : Valid 1085447 ⟨84665,1085443,12,119⟩ ∧ Bounds ⟨84665,1085443,12,119⟩ := by
  refine useSegment (k := 8192) piece66 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece68 : Valid 1101831 ⟨85845,1101811,8,147⟩ ∧ Bounds ⟨85845,1101811,8,147⟩ := by
  refine useSegment (k := 8192) piece67 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece69 : Valid 1118215 ⟨87053,1118203,6,159⟩ ∧ Bounds ⟨87053,1118203,6,159⟩ := by
  refine useSegment (k := 8192) piece68 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece70 : Valid 1134599 ⟨88220,1134587,4,136⟩ ∧ Bounds ⟨88220,1134587,4,136⟩ := by
  refine useSegment (k := 8192) piece69 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece71 : Valid 1150983 ⟨89377,1150973,16,139⟩ ∧ Bounds ⟨89377,1150973,16,139⟩ := by
  refine useSegment (k := 8192) piece70 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece72 : Valid 1167367 ⟨90579,1167359,10,140⟩ ∧ Bounds ⟨90579,1167359,10,140⟩ := by
  refine useSegment (k := 8192) piece71 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece73 : Valid 1183751 ⟨91766,1183739,6,130⟩ ∧ Bounds ⟨91766,1183739,6,130⟩ := by
  refine useSegment (k := 8192) piece72 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece74 : Valid 1200135 ⟨92942,1200109,26,118⟩ ∧ Bounds ⟨92942,1200109,26,118⟩ := by
  refine useSegment (k := 8192) piece73 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece75 : Valid 1216519 ⟨94091,1216507,18,100⟩ ∧ Bounds ⟨94091,1216507,18,100⟩ := by
  refine useSegment (k := 8192) piece74 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece76 : Valid 1232903 ⟨95254,1232893,14,114⟩ ∧ Bounds ⟨95254,1232893,14,114⟩ := by
  refine useSegment (k := 8192) piece75 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece77 : Valid 1249287 ⟨96415,1249273,26,133⟩ ∧ Bounds ⟨96415,1249273,26,133⟩ := by
  refine useSegment (k := 8192) piece76 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece78 : Valid 1265671 ⟨97587,1265657,4,147⟩ ∧ Bounds ⟨97587,1265657,4,147⟩ := by
  refine useSegment (k := 8192) piece77 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece79 : Valid 1282055 ⟨98751,1282051,18,113⟩ ∧ Bounds ⟨98751,1282051,18,113⟩ := by
  refine useSegment (k := 8192) piece78 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece80 : Valid 1298439 ⟨99914,1298387,16,128⟩ ∧ Bounds ⟨99914,1298387,16,128⟩ := by
  refine useSegment (k := 8192) piece79 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece81 : Valid 1314823 ⟨101066,1314821,12,131⟩ ∧ Bounds ⟨101066,1314821,12,131⟩ := by
  refine useSegment (k := 8192) piece80 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece82 : Valid 1331207 ⟨102221,1331153,30,134⟩ ∧ Bounds ⟨102221,1331153,30,134⟩ := by
  refine useSegment (k := 8192) piece81 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece83 : Valid 1347591 ⟨103388,1347587,18,115⟩ ∧ Bounds ⟨103388,1347587,18,115⟩ := by
  refine useSegment (k := 8192) piece82 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece84 : Valid 1363975 ⟨104542,1363963,14,120⟩ ∧ Bounds ⟨104542,1363963,14,120⟩ := by
  refine useSegment (k := 8192) piece83 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece85 : Valid 1380359 ⟨105714,1380341,12,123⟩ ∧ Bounds ⟨105714,1380341,12,123⟩ := by
  refine useSegment (k := 8192) piece84 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece86 : Valid 1396743 ⟨106869,1396723,12,120⟩ ∧ Bounds ⟨106869,1396723,12,120⟩ := by
  refine useSegment (k := 8192) piece85 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece87 : Valid 1413127 ⟨108039,1413107,4,125⟩ ∧ Bounds ⟨108039,1413107,4,125⟩ := by
  refine useSegment (k := 8192) piece86 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece88 : Valid 1429511 ⟨109162,1429507,26,114⟩ ∧ Bounds ⟨109162,1429507,26,114⟩ := by
  refine useSegment (k := 8192) piece87 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece89 : Valid 1445895 ⟨110336,1445887,8,115⟩ ∧ Bounds ⟨110336,1445887,8,115⟩ := by
  refine useSegment (k := 8192) piece88 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece90 : Valid 1462279 ⟨111504,1462249,2,113⟩ ∧ Bounds ⟨111504,1462249,2,113⟩ := by
  refine useSegment (k := 8192) piece89 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece91 : Valid 1478663 ⟨112647,1478639,12,127⟩ ∧ Bounds ⟨112647,1478639,12,127⟩ := by
  refine useSegment (k := 8192) piece90 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece92 : Valid 1495047 ⟨113826,1495019,10,102⟩ ∧ Bounds ⟨113826,1495019,10,102⟩ := by
  refine useSegment (k := 8192) piece91 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece93 : Valid 1511431 ⟨114992,1511429,6,98⟩ ∧ Bounds ⟨114992,1511429,6,98⟩ := by
  refine useSegment (k := 8192) piece92 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece94 : Valid 1527815 ⟨116124,1527811,8,86⟩ ∧ Bounds ⟨116124,1527811,8,86⟩ := by
  refine useSegment (k := 8192) piece93 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece95 : Valid 1544199 ⟨117250,1544177,6,78⟩ ∧ Bounds ⟨117250,1544177,6,78⟩ := by
  refine useSegment (k := 8192) piece94 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece96 : Valid 1560583 ⟨118414,1560569,22,61⟩ ∧ Bounds ⟨118414,1560569,22,61⟩ := by
  refine useSegment (k := 8192) piece95 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece97 : Valid 1576967 ⟨119552,1576957,6,50⟩ ∧ Bounds ⟨119552,1576957,6,50⟩ := by
  refine useSegment (k := 8192) piece96 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece98 : Valid 1593351 ⟨120669,1593349,8,17⟩ ∧ Bounds ⟨120669,1593349,8,17⟩ := by
  refine useSegment (k := 8192) piece97 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece99 : Valid 1609735 ⟨121826,1609717,24,-24⟩ ∧ Bounds ⟨121826,1609717,24,-24⟩ := by
  refine useSegment (k := 8192) piece98 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece100 : Valid 1626119 ⟨122967,1626109,18,-11⟩ ∧ Bounds ⟨122967,1626109,18,-11⟩ := by
  refine useSegment (k := 8192) piece99 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece101 : Valid 1642503 ⟨124106,1642483,2,-15⟩ ∧ Bounds ⟨124106,1642483,2,-15⟩ := by
  refine useSegment (k := 8192) piece100 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece102 : Valid 1658887 ⟨125260,1658873,4,-14⟩ ∧ Bounds ⟨125260,1658873,4,-14⟩ := by
  refine useSegment (k := 8192) piece101 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece103 : Valid 1675271 ⟨126410,1675259,42,-4⟩ ∧ Bounds ⟨126410,1675259,42,-4⟩ := by
  refine useSegment (k := 8192) piece102 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece104 : Valid 1691655 ⟨127545,1691647,14,-9⟩ ∧ Bounds ⟨127545,1691647,14,-9⟩ := by
  refine useSegment (k := 8192) piece103 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece105 : Valid 1708039 ⟨128698,1708037,4,-17⟩ ∧ Bounds ⟨128698,1708037,4,-17⟩ := by
  refine useSegment (k := 8192) piece104 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece106 : Valid 1724423 ⟨129816,1724417,4,-36⟩ ∧ Bounds ⟨129816,1724417,4,-36⟩ := by
  refine useSegment (k := 8192) piece105 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece107 : Valid 1740807 ⟨130959,1740793,6,-39⟩ ∧ Bounds ⟨130959,1740793,6,-39⟩ := by
  refine useSegment (k := 8192) piece106 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece108 : Valid 1757191 ⟨132108,1757153,10,-43⟩ ∧ Bounds ⟨132108,1757153,10,-43⟩ := by
  refine useSegment (k := 8192) piece107 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece109 : Valid 1773575 ⟨133210,1773571,48,-58⟩ ∧ Bounds ⟨133210,1773571,48,-58⟩ := by
  refine useSegment (k := 8192) piece108 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece110 : Valid 1789959 ⟨134353,1789951,24,-57⟩ ∧ Bounds ⟨134353,1789951,24,-57⟩ := by
  refine useSegment (k := 8192) piece109 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece111 : Valid 1806343 ⟨135510,1806341,10,-62⟩ ∧ Bounds ⟨135510,1806341,10,-62⟩ := by
  refine useSegment (k := 8192) piece110 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece112 : Valid 1822727 ⟨136638,1822703,10,-63⟩ ∧ Bounds ⟨136638,1822703,10,-63⟩ := by
  refine useSegment (k := 8192) piece111 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece113 : Valid 1839111 ⟨137777,1839091,18,-62⟩ ∧ Bounds ⟨137777,1839091,18,-62⟩ := by
  refine useSegment (k := 8192) piece112 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece114 : Valid 1855495 ⟨138930,1855463,6,-70⟩ ∧ Bounds ⟨138930,1855463,6,-70⟩ := by
  refine useSegment (k := 8192) piece113 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece115 : Valid 1871879 ⟨140084,1871851,8,-84⟩ ∧ Bounds ⟨140084,1871851,8,-84⟩ := by
  refine useSegment (k := 8192) piece114 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece116 : Valid 1888263 ⟨141217,1888253,6,-72⟩ ∧ Bounds ⟨141217,1888253,6,-72⟩ := by
  refine useSegment (k := 8192) piece115 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece117 : Valid 1904647 ⟨142340,1904621,24,-48⟩ ∧ Bounds ⟨142340,1904621,24,-48⟩ := by
  refine useSegment (k := 8192) piece116 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece118 : Valid 1921031 ⟨143489,1921027,6,-61⟩ ∧ Bounds ⟨143489,1921027,6,-61⟩ := by
  refine useSegment (k := 8192) piece117 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece119 : Valid 1937415 ⟨144621,1937401,12,-73⟩ ∧ Bounds ⟨144621,1937401,12,-73⟩ := by
  refine useSegment (k := 8192) piece118 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece120 : Valid 1953799 ⟨145759,1953767,6,-98⟩ ∧ Bounds ⟨145759,1953767,6,-98⟩ := by
  refine useSegment (k := 8192) piece119 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece121 : Valid 1970183 ⟨146866,1970161,12,-92⟩ ∧ Bounds ⟨146866,1970161,12,-92⟩ := by
  refine useSegment (k := 8192) piece120 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece122 : Valid 1986567 ⟨147988,1986553,6,-68⟩ ∧ Bounds ⟨147988,1986553,6,-68⟩ := by
  refine useSegment (k := 8192) piece121 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece123 : Valid 2002951 ⟨149134,2002939,2,-84⟩ ∧ Bounds ⟨149134,2002939,2,-84⟩ := by
  refine useSegment (k := 8192) piece122 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece124 : Valid 2019335 ⟨150283,2019317,28,-96⟩ ∧ Bounds ⟨150283,2019317,28,-96⟩ := by
  refine useSegment (k := 8192) piece123 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece125 : Valid 2035719 ⟨151422,2035687,6,-84⟩ ∧ Bounds ⟨151422,2035687,6,-84⟩ := by
  refine useSegment (k := 8192) piece124 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece126 : Valid 2052103 ⟨152526,2052097,38,-100⟩ ∧ Bounds ⟨152526,2052097,38,-100⟩ := by
  refine useSegment (k := 8192) piece125 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece127 : Valid 2068487 ⟨153658,2068477,6,-111⟩ ∧ Bounds ⟨153658,2068477,6,-111⟩ := by
  refine useSegment (k := 8192) piece126 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece128 : Valid 2084871 ⟨154764,2084833,42,-96⟩ ∧ Bounds ⟨154764,2084833,42,-96⟩ := by
  refine useSegment (k := 8192) piece127 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece129 : Valid 2101255 ⟨155899,2101249,2,-138⟩ ∧ Bounds ⟨155899,2101249,2,-138⟩ := by
  refine useSegment (k := 8192) piece128 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece130 : Valid 2117639 ⟨157031,2117623,12,-128⟩ ∧ Bounds ⟨157031,2117623,12,-128⟩ := by
  refine useSegment (k := 8192) piece129 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece131 : Valid 2134023 ⟨158151,2134021,2,-142⟩ ∧ Bounds ⟨158151,2134021,2,-142⟩ := by
  refine useSegment (k := 8192) piece130 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece132 : Valid 2150407 ⟨159271,2150399,16,-109⟩ ∧ Bounds ⟨159271,2150399,16,-109⟩ := by
  refine useSegment (k := 8192) piece131 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece133 : Valid 2166791 ⟨160408,2166763,42,-141⟩ ∧ Bounds ⟨160408,2166763,42,-141⟩ := by
  refine useSegment (k := 8192) piece132 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece134 : Valid 2183175 ⟨161522,2183171,30,-126⟩ ∧ Bounds ⟨161522,2183171,30,-126⟩ := by
  refine useSegment (k := 8192) piece133 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece135 : Valid 2199559 ⟨162635,2199529,6,-114⟩ ∧ Bounds ⟨162635,2199529,6,-114⟩ := by
  refine useSegment (k := 8192) piece134 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece136 : Valid 2215943 ⟨163754,2215931,10,-98⟩ ∧ Bounds ⟨163754,2215931,10,-98⟩ := by
  refine useSegment (k := 8192) piece135 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece137 : Valid 2232327 ⟨164872,2232323,6,-128⟩ ∧ Bounds ⟨164872,2232323,6,-128⟩ := by
  refine useSegment (k := 8192) piece136 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece138 : Valid 2248711 ⟨165998,2248703,4,-133⟩ ∧ Bounds ⟨165998,2248703,4,-133⟩ := by
  refine useSegment (k := 8192) piece137 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece139 : Valid 2265095 ⟨167126,2265079,30,-151⟩ ∧ Bounds ⟨167126,2265079,30,-151⟩ := by
  refine useSegment (k := 8192) piece138 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece140 : Valid 2281479 ⟨168261,2281429,26,-166⟩ ∧ Bounds ⟨168261,2281429,26,-166⟩ := by
  refine useSegment (k := 8192) piece139 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece141 : Valid 2297863 ⟨169358,2297857,8,-166⟩ ∧ Bounds ⟨169358,2297857,8,-166⟩ := by
  refine useSegment (k := 8192) piece140 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece142 : Valid 2314247 ⟨170479,2314241,10,-160⟩ ∧ Bounds ⟨170479,2314241,10,-160⟩ := by
  refine useSegment (k := 8192) piece141 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece143 : Valid 2330631 ⟨171568,2330617,26,-126⟩ ∧ Bounds ⟨171568,2330617,26,-126⟩ := by
  refine useSegment (k := 8192) piece142 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece144 : Valid 2347015 ⟨172671,2347001,4,-121⟩ ∧ Bounds ⟨172671,2347001,4,-121⟩ := by
  refine useSegment (k := 8192) piece143 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece145 : Valid 2363399 ⟨173795,2363393,34,-138⟩ ∧ Bounds ⟨173795,2363393,34,-138⟩ := by
  refine useSegment (k := 8192) piece144 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece146 : Valid 2379783 ⟨174903,2379781,20,-146⟩ ∧ Bounds ⟨174903,2379781,20,-146⟩ := by
  refine useSegment (k := 8192) piece145 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece147 : Valid 2396167 ⟨176019,2396153,16,-120⟩ ∧ Bounds ⟨176019,2396153,16,-120⟩ := by
  refine useSegment (k := 8192) piece146 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece148 : Valid 2412551 ⟨177129,2412547,6,-136⟩ ∧ Bounds ⟨177129,2412547,6,-136⟩ := by
  refine useSegment (k := 8192) piece147 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece149 : Valid 2428935 ⟨178258,2428931,12,-136⟩ ∧ Bounds ⟨178258,2428931,12,-136⟩ := by
  refine useSegment (k := 8192) piece148 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece150 : Valid 2445319 ⟨179357,2445301,18,-143⟩ ∧ Bounds ⟨179357,2445301,18,-143⟩ := by
  refine useSegment (k := 8192) piece149 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece151 : Valid 2461703 ⟨180485,2461649,6,-157⟩ ∧ Bounds ⟨180485,2461649,6,-157⟩ := by
  refine useSegment (k := 8192) piece150 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece152 : Valid 2478087 ⟨181583,2478083,16,-151⟩ ∧ Bounds ⟨181583,2478083,16,-151⟩ := by
  refine useSegment (k := 8192) piece151 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece153 : Valid 2494471 ⟨182692,2494469,6,-199⟩ ∧ Bounds ⟨182692,2494469,6,-199⟩ := by
  refine useSegment (k := 8192) piece152 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece154 : Valid 2510855 ⟨183805,2510843,40,-241⟩ ∧ Bounds ⟨183805,2510843,40,-241⟩ := by
  refine useSegment (k := 8192) piece153 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece155 : Valid 2527239 ⟨184933,2527223,4,-241⟩ ∧ Bounds ⟨184933,2527223,4,-241⟩ := by
  refine useSegment (k := 8192) piece154 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece156 : Valid 2543623 ⟨186028,2543621,4,-241⟩ ∧ Bounds ⟨186028,2543621,4,-241⟩ := by
  refine useSegment (k := 8192) piece155 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece157 : Valid 2560007 ⟨187133,2559989,6,-220⟩ ∧ Bounds ⟨187133,2559989,6,-220⟩ := by
  refine useSegment (k := 8192) piece156 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece158 : Valid 2576391 ⟨188256,2576369,6,-262⟩ ∧ Bounds ⟨188256,2576369,6,-262⟩ := by
  refine useSegment (k := 8192) piece157 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece159 : Valid 2592775 ⟨189384,2592773,4,-247⟩ ∧ Bounds ⟨189384,2592773,4,-247⟩ := by
  refine useSegment (k := 8192) piece158 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece160 : Valid 2609159 ⟨190474,2609147,40,-258⟩ ∧ Bounds ⟨190474,2609147,40,-258⟩ := by
  refine useSegment (k := 8192) piece159 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece161 : Valid 2625543 ⟨191590,2625541,8,-291⟩ ∧ Bounds ⟨191590,2625541,8,-291⟩ := by
  refine useSegment (k := 8192) piece160 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece162 : Valid 2641927 ⟨192704,2641921,12,-289⟩ ∧ Bounds ⟨192704,2641921,12,-289⟩ := by
  refine useSegment (k := 8192) piece161 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece163 : Valid 2658311 ⟨193832,2658301,12,-297⟩ ∧ Bounds ⟨193832,2658301,12,-297⟩ := by
  refine useSegment (k := 8192) piece162 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece164 : Valid 2674695 ⟨194915,2674691,18,-273⟩ ∧ Bounds ⟨194915,2674691,18,-273⟩ := by
  refine useSegment (k := 8192) piece163 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece165 : Valid 2691079 ⟨196035,2691067,6,-237⟩ ∧ Bounds ⟨196035,2691067,6,-237⟩ := by
  refine useSegment (k := 8192) piece164 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece166 : Valid 2707463 ⟨197150,2707459,2,-225⟩ ∧ Bounds ⟨197150,2707459,2,-225⟩ := by
  refine useSegment (k := 8192) piece165 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece167 : Valid 2723847 ⟨198266,2723839,2,-231⟩ ∧ Bounds ⟨198266,2723839,2,-231⟩ := by
  refine useSegment (k := 8192) piece166 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece168 : Valid 2740231 ⟨199338,2740223,4,-212⟩ ∧ Bounds ⟨199338,2740223,4,-212⟩ := by
  refine useSegment (k := 8192) piece167 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece169 : Valid 2756615 ⟨200433,2756609,6,-240⟩ ∧ Bounds ⟨200433,2756609,6,-240⟩ := by
  refine useSegment (k := 8192) piece168 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece170 : Valid 2772999 ⟨201544,2772997,20,-248⟩ ∧ Bounds ⟨201544,2772997,20,-248⟩ := by
  refine useSegment (k := 8192) piece169 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece171 : Valid 2789383 ⟨202641,2789351,10,-227⟩ ∧ Bounds ⟨202641,2789351,10,-227⟩ := by
  refine useSegment (k := 8192) piece170 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece172 : Valid 2805767 ⟨203761,2805763,6,-223⟩ ∧ Bounds ⟨203761,2805763,6,-223⟩ := by
  refine useSegment (k := 8192) piece171 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece173 : Valid 2822151 ⟨204898,2822143,6,-217⟩ ∧ Bounds ⟨204898,2822143,6,-217⟩ := by
  refine useSegment (k := 8192) piece172 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece174 : Valid 2838535 ⟨206020,2838487,6,-233⟩ ∧ Bounds ⟨206020,2838487,6,-233⟩ := by
  refine useSegment (k := 8192) piece173 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece175 : Valid 2854919 ⟨207113,2854903,14,-248⟩ ∧ Bounds ⟨207113,2854903,14,-248⟩ := by
  refine useSegment (k := 8192) piece174 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece176 : Valid 2871303 ⟨208202,2871293,4,-256⟩ ∧ Bounds ⟨208202,2871293,4,-256⟩ := by
  refine useSegment (k := 8192) piece175 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece177 : Valid 2887687 ⟨209287,2887669,6,-233⟩ ∧ Bounds ⟨209287,2887669,6,-233⟩ := by
  refine useSegment (k := 8192) piece176 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece178 : Valid 2904071 ⟨210377,2904067,6,-239⟩ ∧ Bounds ⟨210377,2904067,6,-239⟩ := by
  refine useSegment (k := 8192) piece177 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece179 : Valid 2920455 ⟨211491,2920453,26,-245⟩ ∧ Bounds ⟨211491,2920453,26,-245⟩ := by
  refine useSegment (k := 8192) piece178 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece180 : Valid 2936839 ⟨212582,2936837,4,-240⟩ ∧ Bounds ⟨212582,2936837,4,-240⟩ := by
  refine useSegment (k := 8192) piece179 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece181 : Valid 2953223 ⟨213677,2953219,12,-228⟩ ∧ Bounds ⟨213677,2953219,12,-228⟩ := by
  refine useSegment (k := 8192) piece180 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece182 : Valid 2969607 ⟨214769,2969597,6,-231⟩ ∧ Bounds ⟨214769,2969597,6,-231⟩ := by
  refine useSegment (k := 8192) piece181 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece183 : Valid 2985991 ⟨215879,2985979,6,-244⟩ ∧ Bounds ⟨215879,2985979,6,-244⟩ := by
  refine useSegment (k := 8192) piece182 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece184 : Valid 3002375 ⟨216968,3002369,42,-224⟩ ∧ Bounds ⟨216968,3002369,42,-224⟩ := by
  refine useSegment (k := 8192) piece183 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece185 : Valid 3018759 ⟨218071,3018733,24,-225⟩ ∧ Bounds ⟨218071,3018733,24,-225⟩ := by
  refine useSegment (k := 8192) piece184 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece186 : Valid 3035143 ⟨219156,3035113,14,-206⟩ ∧ Bounds ⟨219156,3035113,14,-206⟩ := by
  refine useSegment (k := 8192) piece185 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece187 : Valid 3051527 ⟨220231,3051511,18,-196⟩ ∧ Bounds ⟨220231,3051511,18,-196⟩ := by
  refine useSegment (k := 8192) piece186 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece188 : Valid 3067911 ⟨221311,3067903,12,-188⟩ ∧ Bounds ⟨221311,3067903,12,-188⟩ := by
  refine useSegment (k := 8192) piece187 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece189 : Valid 3084295 ⟨222434,3084287,40,-184⟩ ∧ Bounds ⟨222434,3084287,40,-184⟩ := by
  refine useSegment (k := 8192) piece188 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece190 : Valid 3100679 ⟨223528,3100663,2,-203⟩ ∧ Bounds ⟨223528,3100663,2,-203⟩ := by
  refine useSegment (k := 8192) piece189 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece191 : Valid 3117063 ⟨224640,3117053,10,-183⟩ ∧ Bounds ⟨224640,3117053,10,-183⟩ := by
  refine useSegment (k := 8192) piece190 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece192 : Valid 3133447 ⟨225740,3133441,2,-195⟩ ∧ Bounds ⟨225740,3133441,2,-195⟩ := by
  refine useSegment (k := 8192) piece191 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece193 : Valid 3149831 ⟨226819,3149821,8,-192⟩ ∧ Bounds ⟨226819,3149821,8,-192⟩ := by
  refine useSegment (k := 8192) piece192 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece194 : Valid 3166215 ⟨227930,3166213,2,-200⟩ ∧ Bounds ⟨227930,3166213,2,-200⟩ := by
  refine useSegment (k := 8192) piece193 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece195 : Valid 3182599 ⟨229021,3182591,18,-165⟩ ∧ Bounds ⟨229021,3182591,18,-165⟩ := by
  refine useSegment (k := 8192) piece194 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece196 : Valid 3198983 ⟨230139,3198977,10,-148⟩ ∧ Bounds ⟨230139,3198977,10,-148⟩ := by
  refine useSegment (k := 8192) piece195 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece197 : Valid 3215367 ⟨231259,3215347,6,-155⟩ ∧ Bounds ⟨231259,3215347,6,-155⟩ := by
  refine useSegment (k := 8192) piece196 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece198 : Valid 3231751 ⟨232353,3231737,10,-182⟩ ∧ Bounds ⟨232353,3231737,10,-182⟩ := by
  refine useSegment (k := 8192) piece197 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece199 : Valid 3248135 ⟨233459,3248131,20,-192⟩ ∧ Bounds ⟨233459,3248131,20,-192⟩ := by
  refine useSegment (k := 8192) piece198 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece200 : Valid 3264519 ⟨234542,3264491,42,-192⟩ ∧ Bounds ⟨234542,3264491,42,-192⟩ := by
  refine useSegment (k := 8192) piece199 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece201 : Valid 3280903 ⟨235645,3280897,8,-199⟩ ∧ Bounds ⟨235645,3280897,8,-199⟩ := by
  refine useSegment (k := 8192) piece200 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece202 : Valid 3297287 ⟨236730,3297263,12,-171⟩ ∧ Bounds ⟨236730,3297263,12,-171⟩ := by
  refine useSegment (k := 8192) piece201 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece203 : Valid 3313671 ⟨237817,3313669,6,-166⟩ ∧ Bounds ⟨237817,3313669,6,-166⟩ := by
  refine useSegment (k := 8192) piece202 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece204 : Valid 3330055 ⟨238911,3330053,40,-177⟩ ∧ Bounds ⟨238911,3330053,40,-177⟩ := by
  refine useSegment (k := 8192) piece203 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece205 : Valid 3346439 ⟨239985,3346417,44,-151⟩ ∧ Bounds ⟨239985,3346417,44,-151⟩ := by
  refine useSegment (k := 8192) piece204 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece206 : Valid 3362823 ⟨241033,3362809,68,-146⟩ ∧ Bounds ⟨241033,3362809,68,-146⟩ := by
  refine useSegment (k := 8192) piece205 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece207 : Valid 3379207 ⟨242158,3379177,30,-145⟩ ∧ Bounds ⟨242158,3379177,30,-145⟩ := by
  refine useSegment (k := 8192) piece206 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece208 : Valid 3395591 ⟨243242,3395573,4,-162⟩ ∧ Bounds ⟨243242,3395573,4,-162⟩ := by
  refine useSegment (k := 8192) piece207 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece209 : Valid 3411975 ⟨244359,3411971,22,-191⟩ ∧ Bounds ⟨244359,3411971,22,-191⟩ := by
  refine useSegment (k := 8192) piece208 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece210 : Valid 3428359 ⟨245447,3428353,24,-167⟩ ∧ Bounds ⟨245447,3428353,24,-167⟩ := by
  refine useSegment (k := 8192) piece209 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece211 : Valid 3444743 ⟨246560,3444739,26,-158⟩ ∧ Bounds ⟨246560,3444739,26,-158⟩ := by
  refine useSegment (k := 8192) piece210 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece212 : Valid 3461127 ⟨247625,3461123,24,-136⟩ ∧ Bounds ⟨247625,3461123,24,-136⟩ := by
  refine useSegment (k := 8192) piece211 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece213 : Valid 3477511 ⟨248683,3477499,6,-145⟩ ∧ Bounds ⟨248683,3477499,6,-145⟩ := by
  refine useSegment (k := 8192) piece212 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece214 : Valid 3493895 ⟨249747,3493883,24,-129⟩ ∧ Bounds ⟨249747,3493883,24,-129⟩ := by
  refine useSegment (k := 8192) piece213 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece215 : Valid 3510279 ⟨250814,3510277,6,-116⟩ ∧ Bounds ⟨250814,3510277,6,-116⟩ := by
  refine useSegment (k := 8192) piece214 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece216 : Valid 3526663 ⟨251882,3526657,20,-137⟩ ∧ Bounds ⟨251882,3526657,20,-137⟩ := by
  refine useSegment (k := 8192) piece215 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece217 : Valid 3543047 ⟨252952,3543041,4,-122⟩ ∧ Bounds ⟨252952,3543041,4,-122⟩ := by
  refine useSegment (k := 8192) piece216 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece218 : Valid 3559431 ⟨254038,3559421,4,-118⟩ ∧ Bounds ⟨254038,3559421,4,-118⟩ := by
  refine useSegment (k := 8192) piece217 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece219 : Valid 3575815 ⟨255116,3575783,12,-103⟩ ∧ Bounds ⟨255116,3575783,12,-103⟩ := by
  refine useSegment (k := 8192) piece218 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece220 : Valid 3592199 ⟨256194,3592109,28,-53⟩ ∧ Bounds ⟨256194,3592109,28,-53⟩ := by
  refine useSegment (k := 8192) piece219 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece221 : Valid 3608583 ⟨257312,3608569,18,-26⟩ ∧ Bounds ⟨257312,3608569,18,-26⟩ := by
  refine useSegment (k := 8192) piece220 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece222 : Valid 3624967 ⟨258437,3624949,12,-7⟩ ∧ Bounds ⟨258437,3624949,12,-7⟩ := by
  refine useSegment (k := 8192) piece221 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece223 : Valid 3641351 ⟨259509,3641311,48,-12⟩ ∧ Bounds ⟨259509,3641311,48,-12⟩ := by
  refine useSegment (k := 8192) piece222 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece224 : Valid 3657735 ⟨260568,3657691,12,-15⟩ ∧ Bounds ⟨260568,3657691,12,-15⟩ := by
  refine useSegment (k := 8192) piece223 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece225 : Valid 3674119 ⟨261654,3674101,20,-10⟩ ∧ Bounds ⟨261654,3674101,20,-10⟩ := by
  refine useSegment (k := 8192) piece224 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece226 : Valid 3690503 ⟨262745,3690499,2,-19⟩ ∧ Bounds ⟨262745,3690499,2,-19⟩ := by
  refine useSegment (k := 8192) piece225 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece227 : Valid 3706887 ⟨263844,3706883,22,-16⟩ ∧ Bounds ⟨263844,3706883,22,-16⟩ := by
  refine useSegment (k := 8192) piece226 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece228 : Valid 3723271 ⟨264931,3723233,6,-30⟩ ∧ Bounds ⟨264931,3723233,6,-30⟩ := by
  refine useSegment (k := 8192) piece227 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece229 : Valid 3739655 ⟨266045,3739613,22,-11⟩ ∧ Bounds ⟨266045,3739613,22,-11⟩ := by
  refine useSegment (k := 8192) piece228 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece230 : Valid 3756039 ⟨267122,3756037,8,-12⟩ ∧ Bounds ⟨267122,3756037,8,-12⟩ := by
  refine useSegment (k := 8192) piece229 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece231 : Valid 3772423 ⟨268163,3772397,10,-9⟩ ∧ Bounds ⟨268163,3772397,10,-9⟩ := by
  refine useSegment (k := 8192) piece230 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece232 : Valid 3788807 ⟨269253,3788779,32,11⟩ ∧ Bounds ⟨269253,3788779,32,11⟩ := by
  refine useSegment (k := 8192) piece231 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece233 : Valid 3805191 ⟨270337,3805183,12,37⟩ ∧ Bounds ⟨270337,3805183,12,37⟩ := by
  refine useSegment (k := 8192) piece232 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece234 : Valid 3821575 ⟨271432,3821563,50,30⟩ ∧ Bounds ⟨271432,3821563,50,30⟩ := by
  refine useSegment (k := 8192) piece233 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece235 : Valid 3837959 ⟨272512,3837949,26,62⟩ ∧ Bounds ⟨272512,3837949,26,62⟩ := by
  refine useSegment (k := 8192) piece234 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece236 : Valid 3854343 ⟨273601,3854341,30,74⟩ ∧ Bounds ⟨273601,3854341,30,74⟩ := by
  refine useSegment (k := 8192) piece235 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece237 : Valid 3870727 ⟨274666,3870721,2,48⟩ ∧ Bounds ⟨274666,3870721,2,48⟩ := by
  refine useSegment (k := 8192) piece236 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece238 : Valid 3887111 ⟨275740,3887083,26,23⟩ ∧ Bounds ⟨275740,3887083,26,23⟩ := by
  refine useSegment (k := 8192) piece237 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece239 : Valid 3903495 ⟨276823,3903481,2,29⟩ ∧ Bounds ⟨276823,3903481,2,29⟩ := by
  refine useSegment (k := 8192) piece238 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece240 : Valid 3919879 ⟨277912,3919873,14,36⟩ ∧ Bounds ⟨277912,3919873,14,36⟩ := by
  refine useSegment (k := 8192) piece239 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece241 : Valid 3936263 ⟨278996,3936241,2,22⟩ ∧ Bounds ⟨278996,3936241,2,22⟩ := by
  refine useSegment (k := 8192) piece240 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece242 : Valid 3952647 ⟨280097,3952633,32,33⟩ ∧ Bounds ⟨280097,3952633,32,33⟩ := by
  refine useSegment (k := 8192) piece241 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece243 : Valid 3969031 ⟨281132,3969019,18,41⟩ ∧ Bounds ⟨281132,3969019,18,41⟩ := by
  refine useSegment (k := 8192) piece242 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece244 : Valid 3985415 ⟨282209,3985409,6,65⟩ ∧ Bounds ⟨282209,3985409,6,65⟩ := by
  refine useSegment (k := 8192) piece243 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece245 : Valid 4001799 ⟨283271,4001791,12,64⟩ ∧ Bounds ⟨283271,4001791,12,64⟩ := by
  refine useSegment (k := 8192) piece244 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece246 : Valid 4018183 ⟨284349,4018181,22,43⟩ ∧ Bounds ⟨284349,4018181,22,43⟩ := by
  refine useSegment (k := 8192) piece245 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece247 : Valid 4034567 ⟨285434,4034549,6,77⟩ ∧ Bounds ⟨285434,4034549,6,77⟩ := by
  refine useSegment (k := 8192) piece246 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece248 : Valid 4050951 ⟨286554,4050941,10,91⟩ ∧ Bounds ⟨286554,4050941,10,91⟩ := by
  refine useSegment (k := 8192) piece247 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece249 : Valid 4067335 ⟨287609,4067321,12,125⟩ ∧ Bounds ⟨287609,4067321,12,125⟩ := by
  refine useSegment (k := 8192) piece248 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece250 : Valid 4083719 ⟨288688,4083701,4,131⟩ ∧ Bounds ⟨288688,4083701,4,131⟩ := by
  refine useSegment (k := 8192) piece249 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece251 : Valid 4100103 ⟨289778,4100099,30,126⟩ ∧ Bounds ⟨289778,4100099,30,126⟩ := by
  refine useSegment (k := 8192) piece250 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece252 : Valid 4116487 ⟨290852,4116479,6,129⟩ ∧ Bounds ⟨290852,4116479,6,129⟩ := by
  refine useSegment (k := 8192) piece251 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece253 : Valid 4132871 ⟨291888,4132867,36,96⟩ ∧ Bounds ⟨291888,4132867,36,96⟩ := by
  refine useSegment (k := 8192) piece252 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece254 : Valid 4149255 ⟨292953,4149227,36,85⟩ ∧ Bounds ⟨292953,4149227,36,85⟩ := by
  refine useSegment (k := 8192) piece253 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece255 : Valid 4165639 ⟨294068,4165633,2,109⟩ ∧ Bounds ⟨294068,4165633,2,109⟩ := by
  refine useSegment (k := 8192) piece254 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece256 : Valid 4182023 ⟨295122,4182019,8,137⟩ ∧ Bounds ⟨295122,4182019,8,137⟩ := by
  refine useSegment (k := 8192) piece255 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece257 : Valid 4198407 ⟨296211,4198379,22,119⟩ ∧ Bounds ⟨296211,4198379,22,119⟩ := by
  refine useSegment (k := 8192) piece256 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece258 : Valid 4214791 ⟨297295,4214779,18,122⟩ ∧ Bounds ⟨297295,4214779,18,122⟩ := by
  refine useSegment (k := 8192) piece257 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece259 : Valid 4231175 ⟨298356,4231121,10,103⟩ ∧ Bounds ⟨298356,4231121,10,103⟩ := by
  refine useSegment (k := 8192) piece258 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece260 : Valid 4247559 ⟨299414,4247549,10,137⟩ ∧ Bounds ⟨299414,4247549,10,137⟩ := by
  refine useSegment (k := 8192) piece259 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece261 : Valid 4263943 ⟨300505,4263937,8,153⟩ ∧ Bounds ⟨300505,4263937,8,153⟩ := by
  refine useSegment (k := 8192) piece260 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece262 : Valid 4280327 ⟨301564,4280267,10,149⟩ ∧ Bounds ⟨301564,4280267,10,149⟩ := by
  refine useSegment (k := 8192) piece261 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece263 : Valid 4296711 ⟨302605,4296709,6,166⟩ ∧ Bounds ⟨302605,4296709,6,166⟩ := by
  refine useSegment (k := 8192) piece262 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece264 : Valid 4313095 ⟨303688,4313093,12,162⟩ ∧ Bounds ⟨303688,4313093,12,162⟩ := by
  refine useSegment (k := 8192) piece263 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece265 : Valid 4329479 ⟨304762,4329463,14,170⟩ ∧ Bounds ⟨304762,4329463,14,170⟩ := by
  refine useSegment (k := 8192) piece264 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece266 : Valid 4345863 ⟨305824,4345849,12,189⟩ ∧ Bounds ⟨305824,4345849,12,189⟩ := by
  refine useSegment (k := 8192) piece265 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece267 : Valid 4362247 ⟨306869,4362233,10,200⟩ ∧ Bounds ⟨306869,4362233,10,200⟩ := by
  refine useSegment (k := 8192) piece266 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece268 : Valid 4378631 ⟨307947,4378609,50,192⟩ ∧ Bounds ⟨307947,4378609,50,192⟩ := by
  refine useSegment (k := 8192) piece267 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece269 : Valid 4395015 ⟨309013,4394983,56,182⟩ ∧ Bounds ⟨309013,4394983,56,182⟩ := by
  refine useSegment (k := 8192) piece268 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece270 : Valid 4411399 ⟨310070,4411397,6,194⟩ ∧ Bounds ⟨310070,4411397,6,194⟩ := by
  refine useSegment (k := 8192) piece269 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece271 : Valid 4427783 ⟨311180,4427777,6,207⟩ ∧ Bounds ⟨311180,4427777,6,207⟩ := by
  refine useSegment (k := 8192) piece270 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece272 : Valid 4444167 ⟨312278,4444159,12,179⟩ ∧ Bounds ⟨312278,4444159,12,179⟩ := by
  refine useSegment (k := 8192) piece271 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece273 : Valid 4460551 ⟨313359,4460549,12,216⟩ ∧ Bounds ⟨313359,4460549,12,216⟩ := by
  refine useSegment (k := 8192) piece272 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece274 : Valid 4476935 ⟨314433,4476931,2,237⟩ ∧ Bounds ⟨314433,4476931,2,237⟩ := by
  refine useSegment (k := 8192) piece273 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece275 : Valid 4493319 ⟨315517,4493309,12,258⟩ ∧ Bounds ⟨315517,4493309,12,258⟩ := by
  refine useSegment (k := 8192) piece274 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece276 : Valid 4509703 ⟨316580,4509667,20,258⟩ ∧ Bounds ⟨316580,4509667,20,258⟩ := by
  refine useSegment (k := 8192) piece275 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece277 : Valid 4526087 ⟨317620,4526083,26,258⟩ ∧ Bounds ⟨317620,4526083,26,258⟩ := by
  refine useSegment (k := 8192) piece276 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece278 : Valid 4542471 ⟨318679,4542467,10,247⟩ ∧ Bounds ⟨318679,4542467,10,247⟩ := by
  refine useSegment (k := 8192) piece277 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece279 : Valid 4558855 ⟨319750,4558843,20,243⟩ ∧ Bounds ⟨319750,4558843,20,243⟩ := by
  refine useSegment (k := 8192) piece278 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece280 : Valid 4575239 ⟨320824,4575217,6,224⟩ ∧ Bounds ⟨320824,4575217,6,224⟩ := by
  refine useSegment (k := 8192) piece279 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece281 : Valid 4591623 ⟨321900,4591621,2,239⟩ ∧ Bounds ⟨321900,4591621,2,239⟩ := by
  refine useSegment (k := 8192) piece280 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece282 : Valid 4608007 ⟨322967,4607987,24,241⟩ ∧ Bounds ⟨322967,4607987,24,241⟩ := by
  refine useSegment (k := 8192) piece281 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece283 : Valid 4624391 ⟨324034,4624387,6,235⟩ ∧ Bounds ⟨324034,4624387,6,235⟩ := by
  refine useSegment (k := 8192) piece282 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece284 : Valid 4640775 ⟨325104,4640761,2,270⟩ ∧ Bounds ⟨325104,4640761,2,270⟩ := by
  refine useSegment (k := 8192) piece283 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece285 : Valid 4657159 ⟨326139,4657151,10,280⟩ ∧ Bounds ⟨326139,4657151,10,280⟩ := by
  refine useSegment (k := 8192) piece284 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece286 : Valid 4673543 ⟨327218,4673527,8,321⟩ ∧ Bounds ⟨327218,4673527,8,321⟩ := by
  refine useSegment (k := 8192) piece285 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece287 : Valid 4689927 ⟨328316,4689911,10,311⟩ ∧ Bounds ⟨328316,4689911,10,311⟩ := by
  refine useSegment (k := 8192) piece286 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece288 : Valid 4706311 ⟨329378,4706309,18,267⟩ ∧ Bounds ⟨329378,4706309,18,267⟩ := by
  refine useSegment (k := 8192) piece287 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece289 : Valid 4722695 ⟨330446,4722661,30,280⟩ ∧ Bounds ⟨330446,4722661,30,280⟩ := by
  refine useSegment (k := 8192) piece288 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece290 : Valid 4739079 ⟨331526,4739047,6,272⟩ ∧ Bounds ⟨331526,4739047,6,272⟩ := by
  refine useSegment (k := 8192) piece289 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece291 : Valid 4755463 ⟨332564,4755451,14,273⟩ ∧ Bounds ⟨332564,4755451,14,273⟩ := by
  refine useSegment (k := 8192) piece290 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece292 : Valid 4771847 ⟨333627,4771843,2,293⟩ ∧ Bounds ⟨333627,4771843,2,293⟩ := by
  refine useSegment (k := 8192) piece291 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece293 : Valid 4788231 ⟨334681,4788221,24,264⟩ ∧ Bounds ⟨334681,4788221,24,264⟩ := by
  refine useSegment (k := 8192) piece292 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece294 : Valid 4804615 ⟨335754,4804607,18,252⟩ ∧ Bounds ⟨335754,4804607,18,252⟩ := by
  refine useSegment (k := 8192) piece293 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece295 : Valid 4820999 ⟨336810,4820987,4,261⟩ ∧ Bounds ⟨336810,4820987,4,261⟩ := by
  refine useSegment (k := 8192) piece294 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece296 : Valid 4837383 ⟨337880,4837379,6,264⟩ ∧ Bounds ⟨337880,4837379,6,264⟩ := by
  refine useSegment (k := 8192) piece295 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece297 : Valid 4853767 ⟨338946,4853731,2,227⟩ ∧ Bounds ⟨338946,4853731,2,227⟩ := by
  refine useSegment (k := 8192) piece296 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece298 : Valid 4870151 ⟨340017,4870139,6,237⟩ ∧ Bounds ⟨340017,4870139,6,237⟩ := by
  refine useSegment (k := 8192) piece297 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece299 : Valid 4886535 ⟨341079,4886513,12,202⟩ ∧ Bounds ⟨341079,4886513,12,202⟩ := by
  refine useSegment (k := 8192) piece298 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece300 : Valid 4902919 ⟨342194,4902917,4,184⟩ ∧ Bounds ⟨342194,4902917,4,184⟩ := by
  refine useSegment (k := 8192) piece299 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece301 : Valid 4919303 ⟨343230,4919269,2,179⟩ ∧ Bounds ⟨343230,4919269,2,179⟩ := by
  refine useSegment (k := 8192) piece300 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece302 : Valid 4935687 ⟨344305,4935653,6,166⟩ ∧ Bounds ⟨344305,4935653,6,166⟩ := by
  refine useSegment (k := 8192) piece301 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece303 : Valid 4952071 ⟨345365,4952023,26,118⟩ ∧ Bounds ⟨345365,4952023,26,118⟩ := by
  refine useSegment (k := 8192) piece302 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece304 : Valid 4968455 ⟨346457,4968427,18,99⟩ ∧ Bounds ⟨346457,4968427,18,99⟩ := by
  refine useSegment (k := 8192) piece303 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece305 : Valid 4984839 ⟨347518,4984829,12,84⟩ ∧ Bounds ⟨347518,4984829,12,84⟩ := by
  refine useSegment (k := 8192) piece304 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece306 : Valid 5001223 ⟨348593,5001203,6,83⟩ ∧ Bounds ⟨348593,5001203,6,83⟩ := by
  refine useSegment (k := 8192) piece305 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece307 : Valid 5017607 ⟨349635,5017603,14,81⟩ ∧ Bounds ⟨349635,5017603,14,81⟩ := by
  refine useSegment (k := 8192) piece306 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece308 : Valid 5033991 ⟨350704,5033981,12,96⟩ ∧ Bounds ⟨350704,5033981,12,96⟩ := by
  refine useSegment (k := 8192) piece307 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece309 : Valid 5050375 ⟨351740,5050369,8,103⟩ ∧ Bounds ⟨351740,5050369,8,103⟩ := by
  refine useSegment (k := 8192) piece308 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece310 : Valid 5066759 ⟨352812,5066753,24,99⟩ ∧ Bounds ⟨352812,5066753,24,99⟩ := by
  refine useSegment (k := 8192) piece309 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece311 : Valid 5083143 ⟨353877,5083123,2,120⟩ ∧ Bounds ⟨353877,5083123,2,120⟩ := by
  refine useSegment (k := 8192) piece310 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece312 : Valid 5099527 ⟨354939,5099519,60,123⟩ ∧ Bounds ⟨354939,5099519,60,123⟩ := by
  refine useSegment (k := 8192) piece311 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece313 : Valid 5115911 ⟨355986,5115881,18,152⟩ ∧ Bounds ⟨355986,5115881,18,152⟩ := by
  refine useSegment (k := 8192) piece312 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece314 : Valid 5132295 ⟨357051,5132287,8,184⟩ ∧ Bounds ⟨357051,5132287,8,184⟩ := by
  refine useSegment (k := 8192) piece313 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece315 : Valid 5148679 ⟨358109,5148659,36,172⟩ ∧ Bounds ⟨358109,5148659,36,172⟩ := by
  refine useSegment (k := 8192) piece314 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece316 : Valid 5165063 ⟨359162,5165051,30,173⟩ ∧ Bounds ⟨359162,5165051,30,173⟩ := by
  refine useSegment (k := 8192) piece315 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece317 : Valid 5181447 ⟨360211,5181431,40,176⟩ ∧ Bounds ⟨360211,5181431,40,176⟩ := by
  refine useSegment (k := 8192) piece316 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece318 : Valid 5197831 ⟨361261,5197823,34,189⟩ ∧ Bounds ⟨361261,5197823,34,189⟩ := by
  refine useSegment (k := 8192) piece317 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece319 : Valid 5214215 ⟨362339,5214211,12,179⟩ ∧ Bounds ⟨362339,5214211,12,179⟩ := by
  refine useSegment (k := 8192) piece318 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece320 : Valid 5230599 ⟨363404,5230597,24,178⟩ ∧ Bounds ⟨363404,5230597,24,178⟩ := by
  refine useSegment (k := 8192) piece319 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece321 : Valid 5246983 ⟨364473,5246981,4,175⟩ ∧ Bounds ⟨364473,5246981,4,175⟩ := by
  refine useSegment (k := 8192) piece320 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece322 : Valid 5263367 ⟨365533,5263337,4,154⟩ ∧ Bounds ⟨365533,5263337,4,154⟩ := by
  refine useSegment (k := 8192) piece321 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece323 : Valid 5279751 ⟨366601,5279737,6,153⟩ ∧ Bounds ⟨366601,5279737,6,153⟩ := by
  refine useSegment (k := 8192) piece322 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece324 : Valid 5296135 ⟨367660,5296127,6,162⟩ ∧ Bounds ⟨367660,5296127,6,162⟩ := by
  refine useSegment (k := 8192) piece323 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece325 : Valid 5312519 ⟨368705,5312509,2,143⟩ ∧ Bounds ⟨368705,5312509,2,143⟩ := by
  refine useSegment (k := 8192) piece324 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece326 : Valid 5328903 ⟨369763,5328877,14,143⟩ ∧ Bounds ⟨369763,5328877,14,143⟩ := by
  refine useSegment (k := 8192) piece325 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece327 : Valid 5345287 ⟨370828,5345281,8,168⟩ ∧ Bounds ⟨370828,5345281,8,168⟩ := by
  refine useSegment (k := 8192) piece326 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece328 : Valid 5361671 ⟨371888,5361661,2,184⟩ ∧ Bounds ⟨371888,5361661,2,184⟩ := by
  refine useSegment (k := 8192) piece327 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece329 : Valid 5378055 ⟨372941,5378033,4,176⟩ ∧ Bounds ⟨372941,5378033,4,176⟩ := by
  refine useSegment (k := 8192) piece328 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece330 : Valid 5394439 ⟨374001,5394437,30,168⟩ ∧ Bounds ⟨374001,5394437,30,168⟩ := by
  refine useSegment (k := 8192) piece329 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece331 : Valid 5410823 ⟨375047,5410817,4,148⟩ ∧ Bounds ⟨375047,5410817,4,148⟩ := by
  refine useSegment (k := 8192) piece330 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece332 : Valid 5427207 ⟨376108,5427203,36,140⟩ ∧ Bounds ⟨376108,5427203,36,140⟩ := by
  refine useSegment (k := 8192) piece331 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece333 : Valid 5443591 ⟨377156,5443583,16,130⟩ ∧ Bounds ⟨377156,5443583,16,130⟩ := by
  refine useSegment (k := 8192) piece332 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece334 : Valid 5459975 ⟨378229,5459957,4,147⟩ ∧ Bounds ⟨378229,5459957,4,147⟩ := by
  refine useSegment (k := 8192) piece333 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece335 : Valid 5476359 ⟨379275,5476349,6,161⟩ ∧ Bounds ⟨379275,5476349,6,161⟩ := by
  refine useSegment (k := 8192) piece334 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece336 : Valid 5492743 ⟨380315,5492737,6,167⟩ ∧ Bounds ⟨380315,5492737,6,167⟩ := by
  refine useSegment (k := 8192) piece335 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece337 : Valid 5509127 ⟨381392,5509111,12,155⟩ ∧ Bounds ⟨381392,5509111,12,155⟩ := by
  refine useSegment (k := 8192) piece336 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece338 : Valid 5525511 ⟨382419,5525501,10,139⟩ ∧ Bounds ⟨382419,5525501,10,139⟩ := by
  refine useSegment (k := 8192) piece337 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece339 : Valid 5541895 ⟨383477,5541869,12,139⟩ ∧ Bounds ⟨383477,5541869,12,139⟩ := by
  refine useSegment (k := 8192) piece338 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece340 : Valid 5558279 ⟨384503,5558257,14,182⟩ ∧ Bounds ⟨384503,5558257,14,182⟩ := by
  refine useSegment (k := 8192) piece339 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece341 : Valid 5574663 ⟨385573,5574659,16,172⟩ ∧ Bounds ⟨385573,5574659,16,172⟩ := by
  refine useSegment (k := 8192) piece340 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece342 : Valid 5591047 ⟨386613,5591041,2,182⟩ ∧ Bounds ⟨386613,5591041,2,182⟩ := by
  refine useSegment (k := 8192) piece341 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece343 : Valid 5607431 ⟨387660,5607409,6,186⟩ ∧ Bounds ⟨387660,5607409,6,186⟩ := by
  refine useSegment (k := 8192) piece342 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece344 : Valid 5623815 ⟨388709,5623811,22,188⟩ ∧ Bounds ⟨388709,5623811,22,188⟩ := by
  refine useSegment (k := 8192) piece343 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece345 : Valid 5640199 ⟨389763,5640163,6,183⟩ ∧ Bounds ⟨389763,5640163,6,183⟩ := by
  refine useSegment (k := 8192) piece344 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece346 : Valid 5656583 ⟨390801,5656577,18,154⟩ ∧ Bounds ⟨390801,5656577,18,154⟩ := by
  refine useSegment (k := 8192) piece345 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece347 : Valid 5672967 ⟨391848,5672959,30,149⟩ ∧ Bounds ⟨391848,5672959,30,149⟩ := by
  refine useSegment (k := 8192) piece346 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece348 : Valid 5689351 ⟨392887,5689309,20,148⟩ ∧ Bounds ⟨392887,5689309,20,148⟩ := by
  refine useSegment (k := 8192) piece347 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece349 : Valid 5705735 ⟨393976,5705731,32,191⟩ ∧ Bounds ⟨393976,5705731,32,191⟩ := by
  refine useSegment (k := 8192) piece348 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece350 : Valid 5722119 ⟨395042,5722117,6,187⟩ ∧ Bounds ⟨395042,5722117,6,187⟩ := by
  refine useSegment (k := 8192) piece349 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece351 : Valid 5738503 ⟨396066,5738501,4,192⟩ ∧ Bounds ⟨396066,5738501,4,192⟩ := by
  refine useSegment (k := 8192) piece350 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece352 : Valid 5754887 ⟨397143,5754863,46,192⟩ ∧ Bounds ⟨397143,5754863,46,192⟩ := by
  refine useSegment (k := 8192) piece351 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece353 : Valid 5771271 ⟨398161,5771267,4,199⟩ ∧ Bounds ⟨398161,5771267,4,199⟩ := by
  refine useSegment (k := 8192) piece352 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece354 : Valid 5787655 ⟨399198,5787637,6,215⟩ ∧ Bounds ⟨399198,5787637,6,215⟩ := by
  refine useSegment (k := 8192) piece353 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece355 : Valid 5804039 ⟨400255,5804033,10,215⟩ ∧ Bounds ⟨400255,5804033,10,215⟩ := by
  refine useSegment (k := 8192) piece354 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece356 : Valid 5820423 ⟨401304,5820421,32,185⟩ ∧ Bounds ⟨401304,5820421,32,185⟩ := by
  refine useSegment (k := 8192) piece355 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece357 : Valid 5836807 ⟨402344,5836799,28,205⟩ ∧ Bounds ⟨402344,5836799,28,205⟩ := by
  refine useSegment (k := 8192) piece356 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece358 : Valid 5853191 ⟨403415,5853173,24,205⟩ ∧ Bounds ⟨403415,5853173,24,205⟩ := by
  refine useSegment (k := 8192) piece357 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece359 : Valid 5869575 ⟨404440,5869561,44,211⟩ ∧ Bounds ⟨404440,5869561,44,211⟩ := by
  refine useSegment (k := 8192) piece358 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece360 : Valid 5885959 ⟨405521,5885933,22,225⟩ ∧ Bounds ⟨405521,5885933,22,225⟩ := by
  refine useSegment (k := 8192) piece359 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece361 : Valid 5902343 ⟨406580,5902333,12,220⟩ ∧ Bounds ⟨406580,5902333,12,220⟩ := by
  refine useSegment (k := 8192) piece360 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece362 : Valid 5918727 ⟨407667,5918723,24,182⟩ ∧ Bounds ⟨407667,5918723,24,182⟩ := by
  refine useSegment (k := 8192) piece361 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece363 : Valid 5935111 ⟨408724,5935109,16,160⟩ ∧ Bounds ⟨408724,5935109,16,160⟩ := by
  refine useSegment (k := 8192) piece362 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece364 : Valid 5951495 ⟨409765,5951489,30,162⟩ ∧ Bounds ⟨409765,5951489,30,162⟩ := by
  refine useSegment (k := 8192) piece363 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece365 : Valid 5967879 ⟨410808,5967877,26,152⟩ ∧ Bounds ⟨410808,5967877,26,152⟩ := by
  refine useSegment (k := 8192) piece364 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece366 : Valid 5984263 ⟨411838,5984261,4,143⟩ ∧ Bounds ⟨411838,5984261,4,143⟩ := by
  refine useSegment (k := 8192) piece365 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece367 : Valid 6000647 ⟨412894,6000641,22,148⟩ ∧ Bounds ⟨412894,6000641,22,148⟩ := by
  refine useSegment (k := 8192) piece366 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece368 : Valid 6017031 ⟨413957,6017027,6,175⟩ ∧ Bounds ⟨413957,6017027,6,175⟩ := by
  refine useSegment (k := 8192) piece367 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece369 : Valid 6033415 ⟨415021,6033407,4,199⟩ ∧ Bounds ⟨415021,6033407,4,199⟩ := by
  refine useSegment (k := 8192) piece368 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece370 : Valid 6049799 ⟨416024,6049781,18,196⟩ ∧ Bounds ⟨416024,6049781,18,196⟩ := by
  refine useSegment (k := 8192) piece369 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece371 : Valid 6066183 ⟨417081,6066163,6,238⟩ ∧ Bounds ⟨417081,6066163,6,238⟩ := by
  refine useSegment (k := 8192) piece370 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece372 : Valid 6082567 ⟨418133,6082561,84,260⟩ ∧ Bounds ⟨418133,6082561,84,260⟩ := by
  refine useSegment (k := 8192) piece371 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece373 : Valid 6098951 ⟨419175,6098947,6,288⟩ ∧ Bounds ⟨419175,6098947,6,288⟩ := by
  refine useSegment (k := 8192) piece372 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece374 : Valid 6115335 ⟨420237,6115327,14,295⟩ ∧ Bounds ⟨420237,6115327,14,295⟩ := by
  refine useSegment (k := 8192) piece373 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece375 : Valid 6131719 ⟨421277,6131683,2,318⟩ ∧ Bounds ⟨421277,6131683,2,318⟩ := by
  refine useSegment (k := 8192) piece374 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece376 : Valid 6148103 ⟨422313,6148091,22,333⟩ ∧ Bounds ⟨422313,6148091,22,333⟩ := by
  refine useSegment (k := 8192) piece375 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece377 : Valid 6164487 ⟨423376,6164479,18,335⟩ ∧ Bounds ⟨423376,6164479,18,335⟩ := by
  refine useSegment (k := 8192) piece376 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece378 : Valid 6180871 ⟨424437,6180869,22,332⟩ ∧ Bounds ⟨424437,6180869,22,332⟩ := by
  refine useSegment (k := 8192) piece377 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece379 : Valid 6197255 ⟨425461,6197251,12,354⟩ ∧ Bounds ⟨425461,6197251,12,354⟩ := by
  refine useSegment (k := 8192) piece378 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece380 : Valid 6213639 ⟨426514,6213637,20,363⟩ ∧ Bounds ⟨426514,6213637,20,363⟩ := by
  refine useSegment (k := 8192) piece379 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece381 : Valid 6230023 ⟨427547,6230017,60,370⟩ ∧ Bounds ⟨427547,6230017,60,370⟩ := by
  refine useSegment (k := 8192) piece380 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece382 : Valid 6246407 ⟨428591,6246403,24,373⟩ ∧ Bounds ⟨428591,6246403,24,373⟩ := by
  refine useSegment (k := 8192) piece381 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece383 : Valid 6262791 ⟨429647,6262787,10,381⟩ ∧ Bounds ⟨429647,6262787,10,381⟩ := by
  refine useSegment (k := 8192) piece382 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece384 : Valid 6279175 ⟨430692,6279151,20,350⟩ ∧ Bounds ⟨430692,6279151,20,350⟩ := by
  refine useSegment (k := 8192) piece383 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece385 : Valid 6295559 ⟨431771,6295519,12,323⟩ ∧ Bounds ⟨431771,6295519,12,323⟩ := by
  refine useSegment (k := 8192) piece384 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece386 : Valid 6311943 ⟨432842,6311939,16,322⟩ ∧ Bounds ⟨432842,6311939,16,322⟩ := by
  refine useSegment (k := 8192) piece385 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece387 : Valid 6328327 ⟨433895,6328319,28,326⟩ ∧ Bounds ⟨433895,6328319,28,326⟩ := by
  refine useSegment (k := 8192) piece386 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece388 : Valid 6344711 ⟨434934,6344687,18,324⟩ ∧ Bounds ⟨434934,6344687,18,324⟩ := by
  refine useSegment (k := 8192) piece387 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece389 : Valid 6361095 ⟨435967,6361079,6,343⟩ ∧ Bounds ⟨435967,6361079,6,343⟩ := by
  refine useSegment (k := 8192) piece388 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece390 : Valid 6377479 ⟨436982,6377467,6,305⟩ ∧ Bounds ⟨436982,6377467,6,305⟩ := by
  refine useSegment (k := 8192) piece389 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece391 : Valid 6393863 ⟨438007,6393857,10,323⟩ ∧ Bounds ⟨438007,6393857,10,323⟩ := by
  refine useSegment (k := 8192) piece390 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece392 : Valid 6410247 ⟨439055,6410237,6,321⟩ ∧ Bounds ⟨439055,6410237,6,321⟩ := by
  refine useSegment (k := 8192) piece391 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece393 : Valid 6426631 ⟨440111,6426613,2,329⟩ ∧ Bounds ⟨440111,6426613,2,329⟩ := by
  refine useSegment (k := 8192) piece392 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece394 : Valid 6443015 ⟨441131,6443011,12,357⟩ ∧ Bounds ⟨441131,6443011,12,357⟩ := by
  refine useSegment (k := 8192) piece393 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece395 : Valid 6459399 ⟨442176,6459391,30,364⟩ ∧ Bounds ⟨442176,6459391,30,364⟩ := by
  refine useSegment (k := 8192) piece394 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece396 : Valid 6475783 ⟨443211,6475771,18,370⟩ ∧ Bounds ⟨443211,6475771,18,370⟩ := by
  refine useSegment (k := 8192) piece395 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece397 : Valid 6492167 ⟨444261,6492163,24,353⟩ ∧ Bounds ⟨444261,6492163,24,353⟩ := by
  refine useSegment (k := 8192) piece396 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece398 : Valid 6508551 ⟨445311,6508549,38,373⟩ ∧ Bounds ⟨445311,6508549,38,373⟩ := by
  refine useSegment (k := 8192) piece397 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece399 : Valid 6524935 ⟨446355,6524933,42,335⟩ ∧ Bounds ⟨446355,6524933,42,335⟩ := by
  refine useSegment (k := 8192) piece398 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece400 : Valid 6541319 ⟨447393,6541309,18,334⟩ ∧ Bounds ⟨447393,6541309,18,334⟩ := by
  refine useSegment (k := 8192) piece399 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece401 : Valid 6557703 ⟨448433,6557693,4,319⟩ ∧ Bounds ⟨448433,6557693,4,319⟩ := by
  refine useSegment (k := 8192) piece400 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece402 : Valid 6574087 ⟨449494,6574081,2,323⟩ ∧ Bounds ⟨449494,6574081,2,323⟩ := by
  refine useSegment (k := 8192) piece401 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece403 : Valid 6590471 ⟨450554,6590461,2,312⟩ ∧ Bounds ⟨450554,6590461,2,312⟩ := by
  refine useSegment (k := 8192) piece402 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece404 : Valid 6606855 ⟨451605,6606839,6,311⟩ ∧ Bounds ⟨451605,6606839,6,311⟩ := by
  refine useSegment (k := 8192) piece403 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece405 : Valid 6623239 ⟨452655,6623237,6,332⟩ ∧ Bounds ⟨452655,6623237,6,332⟩ := by
  refine useSegment (k := 8192) piece404 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece406 : Valid 6639623 ⟨453671,6639601,8,362⟩ ∧ Bounds ⟨453671,6639601,8,362⟩ := by
  refine useSegment (k := 8192) piece405 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece407 : Valid 6656007 ⟨454714,6656003,6,389⟩ ∧ Bounds ⟨454714,6656003,6,389⟩ := by
  refine useSegment (k := 8192) piece406 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece408 : Valid 6672391 ⟨455743,6672389,30,401⟩ ∧ Bounds ⟨455743,6672389,30,401⟩ := by
  refine useSegment (k := 8192) piece407 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece409 : Valid 6688775 ⟨456766,6688757,30,388⟩ ∧ Bounds ⟨456766,6688757,30,388⟩ := by
  refine useSegment (k := 8192) piece408 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece410 : Valid 6705159 ⟨457826,6705143,10,389⟩ ∧ Bounds ⟨457826,6705143,10,389⟩ := by
  refine useSegment (k := 8192) piece409 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece411 : Valid 6721543 ⟨458892,6721541,18,359⟩ ∧ Bounds ⟨458892,6721541,18,359⟩ := by
  refine useSegment (k := 8192) piece410 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece412 : Valid 6737927 ⟨459945,6737921,18,374⟩ ∧ Bounds ⟨459945,6737921,18,374⟩ := by
  refine useSegment (k := 8192) piece411 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece413 : Valid 6754311 ⟨460982,6754289,6,352⟩ ∧ Bounds ⟨460982,6754289,6,352⟩ := by
  refine useSegment (k := 8192) piece412 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece414 : Valid 6770695 ⟨462031,6770683,26,343⟩ ∧ Bounds ⟨462031,6770683,26,343⟩ := by
  refine useSegment (k := 8192) piece413 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece415 : Valid 6787079 ⟨463064,6787069,8,370⟩ ∧ Bounds ⟨463064,6787069,8,370⟩ := by
  refine useSegment (k := 8192) piece414 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece416 : Valid 6803463 ⟨464099,6803441,4,386⟩ ∧ Bounds ⟨464099,6803441,4,386⟩ := by
  refine useSegment (k := 8192) piece415 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece417 : Valid 6819847 ⟨465147,6819829,32,403⟩ ∧ Bounds ⟨465147,6819829,32,403⟩ := by
  refine useSegment (k := 8192) piece416 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece418 : Valid 6836231 ⟨466181,6836201,10,384⟩ ∧ Bounds ⟨466181,6836201,10,384⟩ := by
  refine useSegment (k := 8192) piece417 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece419 : Valid 6852615 ⟨467223,6852611,4,397⟩ ∧ Bounds ⟨467223,6852611,4,397⟩ := by
  refine useSegment (k := 8192) piece418 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece420 : Valid 6868999 ⟨468316,6868991,4,373⟩ ∧ Bounds ⟨468316,6868991,4,373⟩ := by
  refine useSegment (k := 8192) piece419 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece421 : Valid 6885383 ⟨469360,6885377,6,382⟩ ∧ Bounds ⟨469360,6885377,6,382⟩ := by
  refine useSegment (k := 8192) piece420 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece422 : Valid 6901767 ⟨470394,6901753,2,391⟩ ∧ Bounds ⟨470394,6901753,2,391⟩ := by
  refine useSegment (k := 8192) piece421 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece423 : Valid 6918151 ⟨471427,6918127,24,390⟩ ∧ Bounds ⟨471427,6918127,24,390⟩ := by
  refine useSegment (k := 8192) piece422 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece424 : Valid 6934535 ⟨472470,6934517,4,394⟩ ∧ Bounds ⟨472470,6934517,4,394⟩ := by
  refine useSegment (k := 8192) piece423 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece425 : Valid 6950919 ⟨473524,6950893,6,375⟩ ∧ Bounds ⟨473524,6950893,6,375⟩ := by
  refine useSegment (k := 8192) piece424 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece426 : Valid 6967303 ⟨474578,6967273,2,360⟩ ∧ Bounds ⟨474578,6967273,2,360⟩ := by
  refine useSegment (k := 8192) piece425 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece427 : Valid 6983687 ⟨475607,6983677,6,347⟩ ∧ Bounds ⟨475607,6983677,6,347⟩ := by
  refine useSegment (k := 8192) piece426 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece428 : Valid 7000071 ⟨476653,7000069,8,363⟩ ∧ Bounds ⟨476653,7000069,8,363⟩ := by
  refine useSegment (k := 8192) piece427 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece429 : Valid 7016455 ⟨477669,7016437,6,360⟩ ∧ Bounds ⟨477669,7016437,6,360⟩ := by
  refine useSegment (k := 8192) piece428 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece430 : Valid 7032839 ⟨478738,7032829,26,372⟩ ∧ Bounds ⟨478738,7032829,26,372⟩ := by
  refine useSegment (k := 8192) piece429 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece431 : Valid 7049223 ⟨479812,7049219,6,350⟩ ∧ Bounds ⟨479812,7049219,6,350⟩ := by
  refine useSegment (k := 8192) piece430 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece432 : Valid 7065607 ⟨480827,7065601,20,352⟩ ∧ Bounds ⟨480827,7065601,20,352⟩ := by
  refine useSegment (k := 8192) piece431 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece433 : Valid 7081991 ⟨481868,7081973,12,385⟩ ∧ Bounds ⟨481868,7081973,12,385⟩ := by
  refine useSegment (k := 8192) piece432 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece434 : Valid 7098375 ⟨482913,7098353,16,396⟩ ∧ Bounds ⟨482913,7098353,16,396⟩ := by
  refine useSegment (k := 8192) piece433 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece435 : Valid 7114759 ⟨483976,7114753,20,409⟩ ∧ Bounds ⟨483976,7114753,20,409⟩ := by
  refine useSegment (k := 8192) piece434 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece436 : Valid 7131143 ⟨484968,7131139,6,412⟩ ∧ Bounds ⟨484968,7131139,6,412⟩ := by
  refine useSegment (k := 8192) piece435 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece437 : Valid 7147527 ⟨486005,7147523,16,446⟩ ∧ Bounds ⟨486005,7147523,16,446⟩ := by
  refine useSegment (k := 8192) piece436 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece438 : Valid 7163911 ⟨487040,7163909,36,451⟩ ∧ Bounds ⟨487040,7163909,36,451⟩ := by
  refine useSegment (k := 8192) piece437 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece439 : Valid 7180295 ⟨488067,7180291,12,471⟩ ∧ Bounds ⟨488067,7180291,12,471⟩ := by
  refine useSegment (k := 8192) piece438 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece440 : Valid 7196679 ⟨489107,7196659,6,505⟩ ∧ Bounds ⟨489107,7196659,6,505⟩ := by
  refine useSegment (k := 8192) piece439 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece441 : Valid 7213063 ⟨490146,7213061,28,534⟩ ∧ Bounds ⟨490146,7213061,28,534⟩ := by
  refine useSegment (k := 8192) piece440 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece442 : Valid 7229447 ⟨491182,7229441,22,504⟩ ∧ Bounds ⟨491182,7229441,22,504⟩ := by
  refine useSegment (k := 8192) piece441 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece443 : Valid 7245831 ⟨492220,7245829,20,518⟩ ∧ Bounds ⟨492220,7245829,20,518⟩ := by
  refine useSegment (k := 8192) piece442 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece444 : Valid 7262215 ⟨493260,7262201,10,517⟩ ∧ Bounds ⟨493260,7262201,10,517⟩ := by
  refine useSegment (k := 8192) piece443 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece445 : Valid 7278599 ⟨494310,7278587,16,516⟩ ∧ Bounds ⟨494310,7278587,16,516⟩ := by
  refine useSegment (k := 8192) piece444 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece446 : Valid 7294983 ⟨495348,7294949,6,531⟩ ∧ Bounds ⟨495348,7294949,6,531⟩ := by
  refine useSegment (k := 8192) piece445 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece447 : Valid 7311367 ⟨496377,7311349,2,507⟩ ∧ Bounds ⟨496377,7311349,2,507⟩ := by
  refine useSegment (k := 8192) piece446 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece448 : Valid 7327751 ⟨497415,7327721,12,491⟩ ∧ Bounds ⟨497415,7327721,12,491⟩ := by
  refine useSegment (k := 8192) piece447 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece449 : Valid 7344135 ⟨498421,7344121,80,482⟩ ∧ Bounds ⟨498421,7344121,80,482⟩ := by
  refine useSegment (k := 8192) piece448 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece450 : Valid 7360519 ⟨499468,7360513,12,510⟩ ∧ Bounds ⟨499468,7360513,12,510⟩ := by
  refine useSegment (k := 8192) piece449 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece451 : Valid 7376903 ⟨500522,7376899,20,521⟩ ∧ Bounds ⟨500522,7376899,20,521⟩ := by
  refine useSegment (k := 8192) piece450 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece452 : Valid 7393287 ⟨501542,7393279,6,497⟩ ∧ Bounds ⟨501542,7393279,6,497⟩ := by
  refine useSegment (k := 8192) piece451 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece453 : Valid 7409671 ⟨502560,7409669,40,514⟩ ∧ Bounds ⟨502560,7409669,40,514⟩ := by
  refine useSegment (k := 8192) piece452 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece454 : Valid 7426055 ⟨503608,7426051,12,500⟩ ∧ Bounds ⟨503608,7426051,12,500⟩ := by
  refine useSegment (k := 8192) piece453 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece455 : Valid 7442439 ⟨504645,7442431,32,492⟩ ∧ Bounds ⟨504645,7442431,32,492⟩ := by
  refine useSegment (k := 8192) piece454 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece456 : Valid 7458823 ⟨505686,7458809,12,512⟩ ∧ Bounds ⟨505686,7458809,12,512⟩ := by
  refine useSegment (k := 8192) piece455 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece457 : Valid 7475207 ⟨506701,7475201,4,499⟩ ∧ Bounds ⟨506701,7475201,4,499⟩ := by
  refine useSegment (k := 8192) piece456 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece458 : Valid 7491591 ⟨507745,7491559,2,506⟩ ∧ Bounds ⟨507745,7491559,2,506⟩ := by
  refine useSegment (k := 8192) piece457 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece459 : Valid 7507975 ⟨508760,7507967,4,511⟩ ∧ Bounds ⟨508760,7507967,4,511⟩ := by
  refine useSegment (k := 8192) piece458 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece460 : Valid 7524359 ⟨509777,7524343,26,498⟩ ∧ Bounds ⟨509777,7524343,26,498⟩ := by
  refine useSegment (k := 8192) piece459 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece461 : Valid 7540743 ⟨510810,7540721,4,525⟩ ∧ Bounds ⟨510810,7540721,4,525⟩ := by
  refine useSegment (k := 8192) piece460 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece462 : Valid 7557127 ⟨511873,7557113,22,531⟩ ∧ Bounds ⟨511873,7557113,22,531⟩ := by
  refine useSegment (k := 8192) piece461 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece463 : Valid 7573511 ⟨512889,7573507,26,530⟩ ∧ Bounds ⟨512889,7573507,26,530⟩ := by
  refine useSegment (k := 8192) piece462 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece464 : Valid 7589895 ⟨513913,7589893,26,530⟩ ∧ Bounds ⟨513913,7589893,26,530⟩ := by
  refine useSegment (k := 8192) piece463 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece465 : Valid 7606279 ⟨514979,7606271,28,540⟩ ∧ Bounds ⟨514979,7606271,28,540⟩ := by
  refine useSegment (k := 8192) piece464 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece466 : Valid 7622663 ⟨515986,7622639,6,509⟩ ∧ Bounds ⟨515986,7622639,6,509⟩ := by
  refine useSegment (k := 8192) piece465 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece467 : Valid 7639047 ⟨517038,7639031,40,521⟩ ∧ Bounds ⟨517038,7639031,40,521⟩ := by
  refine useSegment (k := 8192) piece466 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece468 : Valid 7655431 ⟨518087,7655429,16,526⟩ ∧ Bounds ⟨518087,7655429,16,526⟩ := by
  refine useSegment (k := 8192) piece467 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece469 : Valid 7671815 ⟨519115,7671809,10,559⟩ ∧ Bounds ⟨519115,7671809,10,559⟩ := by
  refine useSegment (k := 8192) piece468 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece470 : Valid 7688199 ⟨520154,7688189,16,583⟩ ∧ Bounds ⟨520154,7688189,16,583⟩ := by
  refine useSegment (k := 8192) piece469 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece471 : Valid 7704583 ⟨521192,7704581,4,591⟩ ∧ Bounds ⟨521192,7704581,4,591⟩ := by
  refine useSegment (k := 8192) piece470 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece472 : Valid 7720967 ⟨522233,7720957,8,574⟩ ∧ Bounds ⟨522233,7720957,8,574⟩ := by
  refine useSegment (k := 8192) piece471 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece473 : Valid 7737351 ⟨523245,7737341,4,583⟩ ∧ Bounds ⟨523245,7737341,4,583⟩ := by
  refine useSegment (k := 8192) piece472 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece474 : Valid 7753735 ⟨524269,7753679,6,587⟩ ∧ Bounds ⟨524269,7753679,6,587⟩ := by
  refine useSegment (k := 8192) piece473 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece475 : Valid 7770119 ⟨525274,7770109,8,574⟩ ∧ Bounds ⟨525274,7770109,8,574⟩ := by
  refine useSegment (k := 8192) piece474 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece476 : Valid 7786503 ⟨526309,7786463,12,583⟩ ∧ Bounds ⟨526309,7786463,12,583⟩ := by
  refine useSegment (k := 8192) piece475 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece477 : Valid 7802887 ⟨527331,7802869,20,590⟩ ∧ Bounds ⟨527331,7802869,20,590⟩ := by
  refine useSegment (k := 8192) piece476 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece478 : Valid 7819271 ⟨528377,7819243,6,613⟩ ∧ Bounds ⟨528377,7819243,6,613⟩ := by
  refine useSegment (k := 8192) piece477 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece479 : Valid 7835655 ⟨529404,7835651,4,653⟩ ∧ Bounds ⟨529404,7835651,4,653⟩ := by
  refine useSegment (k := 8192) piece478 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece480 : Valid 7852039 ⟨530466,7852037,36,699⟩ ∧ Bounds ⟨530466,7852037,36,699⟩ := by
  refine useSegment (k := 8192) piece479 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece481 : Valid 7868423 ⟨531486,7868381,18,690⟩ ∧ Bounds ⟨531486,7868381,18,690⟩ := by
  refine useSegment (k := 8192) piece480 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece482 : Valid 7884807 ⟨532546,7884739,8,726⟩ ∧ Bounds ⟨532546,7884739,8,726⟩ := by
  refine useSegment (k := 8192) piece481 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece483 : Valid 7901191 ⟨533570,7901183,12,710⟩ ∧ Bounds ⟨533570,7901183,12,710⟩ := by
  refine useSegment (k := 8192) piece482 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece484 : Valid 7917575 ⟨534607,7917557,16,695⟩ ∧ Bounds ⟨534607,7917557,16,695⟩ := by
  refine useSegment (k := 8192) piece483 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece485 : Valid 7933959 ⟨535633,7933957,30,693⟩ ∧ Bounds ⟨535633,7933957,30,693⟩ := by
  refine useSegment (k := 8192) piece484 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece486 : Valid 7950343 ⟨536668,7950317,6,725⟩ ∧ Bounds ⟨536668,7950317,6,725⟩ := by
  refine useSegment (k := 8192) piece485 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece487 : Valid 7966727 ⟨537685,7966723,20,729⟩ ∧ Bounds ⟨537685,7966723,20,729⟩ := by
  refine useSegment (k := 8192) piece486 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece488 : Valid 7983111 ⟨538716,7983109,60,695⟩ ∧ Bounds ⟨538716,7983109,60,695⟩ := by
  refine useSegment (k := 8192) piece487 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece489 : Valid 7999495 ⟨539746,7999487,10,693⟩ ∧ Bounds ⟨539746,7999487,10,693⟩ := by
  refine useSegment (k := 8192) piece488 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece490 : Valid 8015879 ⟨540771,8015867,4,665⟩ ∧ Bounds ⟨540771,8015867,4,665⟩ := by
  refine useSegment (k := 8192) piece489 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece491 : Valid 8032263 ⟨541790,8032247,18,653⟩ ∧ Bounds ⟨541790,8032247,18,653⟩ := by
  refine useSegment (k := 8192) piece490 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece492 : Valid 8048647 ⟨542814,8048639,10,652⟩ ∧ Bounds ⟨542814,8048639,10,652⟩ := by
  refine useSegment (k := 8192) piece491 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece493 : Valid 8065031 ⟨543870,8065009,2,668⟩ ∧ Bounds ⟨543870,8065009,2,668⟩ := by
  refine useSegment (k := 8192) piece492 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece494 : Valid 8081415 ⟨544881,8081399,16,677⟩ ∧ Bounds ⟨544881,8081399,16,677⟩ := by
  refine useSegment (k := 8192) piece493 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece495 : Valid 8097799 ⟨545883,8097779,12,676⟩ ∧ Bounds ⟨545883,8097779,12,676⟩ := by
  refine useSegment (k := 8192) piece494 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece496 : Valid 8114183 ⟨546906,8114179,2,669⟩ ∧ Bounds ⟨546906,8114179,2,669⟩ := by
  refine useSegment (k := 8192) piece495 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece497 : Valid 8130567 ⟨547950,8130553,6,673⟩ ∧ Bounds ⟨547950,8130553,6,673⟩ := by
  refine useSegment (k := 8192) piece496 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece498 : Valid 8146951 ⟨548953,8146949,12,702⟩ ∧ Bounds ⟨548953,8146949,12,702⟩ := by
  refine useSegment (k := 8192) piece497 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece499 : Valid 8163335 ⟨550016,8163329,10,694⟩ ∧ Bounds ⟨550016,8163329,10,694⟩ := by
  refine useSegment (k := 8192) piece498 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece500 : Valid 8179719 ⟨551032,8179693,14,695⟩ ∧ Bounds ⟨551032,8179693,14,695⟩ := by
  refine useSegment (k := 8192) piece499 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece501 : Valid 8196103 ⟨552065,8196077,16,700⟩ ∧ Bounds ⟨552065,8196077,16,700⟩ := by
  refine useSegment (k := 8192) piece500 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece502 : Valid 8212487 ⟨553113,8212471,18,721⟩ ∧ Bounds ⟨553113,8212471,18,721⟩ := by
  refine useSegment (k := 8192) piece501 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece503 : Valid 8228871 ⟨554143,8228863,36,740⟩ ∧ Bounds ⟨554143,8228863,36,740⟩ := by
  refine useSegment (k := 8192) piece502 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece504 : Valid 8245255 ⟨555197,8245249,6,730⟩ ∧ Bounds ⟨555197,8245249,6,730⟩ := by
  refine useSegment (k := 8192) piece503 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece505 : Valid 8261639 ⟨556191,8261621,48,719⟩ ∧ Bounds ⟨556191,8261621,48,719⟩ := by
  refine useSegment (k := 8192) piece504 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece506 : Valid 8278023 ⟨557220,8278019,6,704⟩ ∧ Bounds ⟨557220,8278019,6,704⟩ := by
  refine useSegment (k := 8192) piece505 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece507 : Valid 8294407 ⟨558249,8294381,12,720⟩ ∧ Bounds ⟨558249,8294381,12,720⟩ := by
  refine useSegment (k := 8192) piece506 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece508 : Valid 8310791 ⟨559282,8310787,6,714⟩ ∧ Bounds ⟨559282,8310787,6,714⟩ := by
  refine useSegment (k := 8192) piece507 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece509 : Valid 8327175 ⟨560305,8327129,12,730⟩ ∧ Bounds ⟨560305,8327129,12,730⟩ := by
  refine useSegment (k := 8192) piece508 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece510 : Valid 8343559 ⟨561347,8343529,6,733⟩ ∧ Bounds ⟨561347,8343529,6,733⟩ := by
  refine useSegment (k := 8192) piece509 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece511 : Valid 8359943 ⟨562384,8359933,6,730⟩ ∧ Bounds ⟨562384,8359933,6,730⟩ := by
  refine useSegment (k := 8192) piece510 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece512 : Valid 8376327 ⟨563382,8376307,8,733⟩ ∧ Bounds ⟨563382,8376307,8,733⟩ := by
  refine useSegment (k := 8192) piece511 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece513 : Valid 8392711 ⟨564425,8392693,24,748⟩ ∧ Bounds ⟨564425,8392693,24,748⟩ := by
  refine useSegment (k := 8192) piece512 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece514 : Valid 8409095 ⟨565445,8409073,12,744⟩ ∧ Bounds ⟨565445,8409073,12,744⟩ := by
  refine useSegment (k := 8192) piece513 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece515 : Valid 8425479 ⟨566470,8425453,6,720⟩ ∧ Bounds ⟨566470,8425453,6,720⟩ := by
  refine useSegment (k := 8192) piece514 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece516 : Valid 8441863 ⟨567476,8441857,20,757⟩ ∧ Bounds ⟨567476,8441857,20,757⟩ := by
  refine useSegment (k := 8192) piece515 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece517 : Valid 8458247 ⟨568494,8458193,4,792⟩ ∧ Bounds ⟨568494,8458193,4,792⟩ := by
  refine useSegment (k := 8192) piece516 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece518 : Valid 8474631 ⟨569508,8474623,2,771⟩ ∧ Bounds ⟨569508,8474623,2,771⟩ := by
  refine useSegment (k := 8192) piece517 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece519 : Valid 8491015 ⟨570555,8491001,52,757⟩ ∧ Bounds ⟨570555,8491001,52,757⟩ := by
  refine useSegment (k := 8192) piece518 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece520 : Valid 8507399 ⟨571583,8507371,8,755⟩ ∧ Bounds ⟨571583,8507371,8,755⟩ := by
  refine useSegment (k := 8192) piece519 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece521 : Valid 8523783 ⟨572637,8523773,4,768⟩ ∧ Bounds ⟨572637,8523773,4,768⟩ := by
  refine useSegment (k := 8192) piece520 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece522 : Valid 8540167 ⟨573668,8540143,2,788⟩ ∧ Bounds ⟨573668,8540143,2,788⟩ := by
  refine useSegment (k := 8192) piece521 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece523 : Valid 8556551 ⟨574707,8556523,2,783⟩ ∧ Bounds ⟨574707,8556523,2,783⟩ := by
  refine useSegment (k := 8192) piece522 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece524 : Valid 8572935 ⟨575729,8572903,32,815⟩ ∧ Bounds ⟨575729,8572903,32,815⟩ := by
  refine useSegment (k := 8192) piece523 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece525 : Valid 8589319 ⟨576768,8589299,10,841⟩ ∧ Bounds ⟨576768,8589299,10,841⟩ := by
  refine useSegment (k := 8192) piece524 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece526 : Valid 8605703 ⟨577799,8605691,54,854⟩ ∧ Bounds ⟨577799,8605691,54,854⟩ := by
  refine useSegment (k := 8192) piece525 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece527 : Valid 8622087 ⟨578840,8622071,30,868⟩ ∧ Bounds ⟨578840,8622071,30,868⟩ := by
  refine useSegment (k := 8192) piece526 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece528 : Valid 8638471 ⟨579864,8638463,6,827⟩ ∧ Bounds ⟨579864,8638463,6,827⟩ := by
  refine useSegment (k := 8192) piece527 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece529 : Valid 8654855 ⟨580892,8654839,2,812⟩ ∧ Bounds ⟨580892,8654839,2,812⟩ := by
  refine useSegment (k := 8192) piece528 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece530 : Valid 8671239 ⟨581921,8671231,12,799⟩ ∧ Bounds ⟨581921,8671231,12,799⟩ := by
  refine useSegment (k := 8192) piece529 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece531 : Valid 8687623 ⟨582936,8687603,4,799⟩ ∧ Bounds ⟨582936,8687603,4,799⟩ := by
  refine useSegment (k := 8192) piece530 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece532 : Valid 8704007 ⟨583964,8703971,28,822⟩ ∧ Bounds ⟨583964,8703971,28,822⟩ := by
  refine useSegment (k := 8192) piece531 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece533 : Valid 8720391 ⟨585006,8720389,42,815⟩ ∧ Bounds ⟨585006,8720389,42,815⟩ := by
  refine useSegment (k := 8192) piece532 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece534 : Valid 8736775 ⟨586029,8736727,8,809⟩ ∧ Bounds ⟨586029,8736727,8,809⟩ := by
  refine useSegment (k := 8192) piece533 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece535 : Valid 8753159 ⟨587051,8753153,4,776⟩ ∧ Bounds ⟨587051,8753153,4,776⟩ := by
  refine useSegment (k := 8192) piece534 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece536 : Valid 8769543 ⟨588105,8769529,12,748⟩ ∧ Bounds ⟨588105,8769529,12,748⟩ := by
  refine useSegment (k := 8192) piece535 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece537 : Valid 8785927 ⟨589142,8785913,16,740⟩ ∧ Bounds ⟨589142,8785913,16,740⟩ := by
  refine useSegment (k := 8192) piece536 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece538 : Valid 8802311 ⟨590144,8802289,8,773⟩ ∧ Bounds ⟨590144,8802289,8,773⟩ := by
  refine useSegment (k := 8192) piece537 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece539 : Valid 8818695 ⟨591164,8818681,8,780⟩ ∧ Bounds ⟨591164,8818681,8,780⟩ := by
  refine useSegment (k := 8192) piece538 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece540 : Valid 8835079 ⟨592179,8835077,54,776⟩ ∧ Bounds ⟨592179,8835077,54,776⟩ := by
  refine useSegment (k := 8192) piece539 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece541 : Valid 8851463 ⟨593194,8851457,18,776⟩ ∧ Bounds ⟨593194,8851457,18,776⟩ := by
  refine useSegment (k := 8192) piece540 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece542 : Valid 8867847 ⟨594196,8867843,46,756⟩ ∧ Bounds ⟨594196,8867843,46,756⟩ := by
  refine useSegment (k := 8192) piece541 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece543 : Valid 8884231 ⟨595225,8884177,14,759⟩ ∧ Bounds ⟨595225,8884177,14,759⟩ := by
  refine useSegment (k := 8192) piece542 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece544 : Valid 8900615 ⟨596253,8900603,24,766⟩ ∧ Bounds ⟨596253,8900603,24,766⟩ := by
  refine useSegment (k := 8192) piece543 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece545 : Valid 8916999 ⟨597279,8916977,46,759⟩ ∧ Bounds ⟨597279,8916977,46,759⟩ := by
  refine useSegment (k := 8192) piece544 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece546 : Valid 8933383 ⟨598313,8933369,30,736⟩ ∧ Bounds ⟨598313,8933369,30,736⟩ := by
  refine useSegment (k := 8192) piece545 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece547 : Valid 8949767 ⟨599339,8949761,4,728⟩ ∧ Bounds ⟨599339,8949761,4,728⟩ := by
  refine useSegment (k := 8192) piece546 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece548 : Valid 8966151 ⟨600351,8966149,12,719⟩ ∧ Bounds ⟨600351,8966149,12,719⟩ := by
  refine useSegment (k := 8192) piece547 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece549 : Valid 8982535 ⟨601371,8982521,4,693⟩ ∧ Bounds ⟨601371,8982521,4,693⟩ := by
  refine useSegment (k := 8192) piece548 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece550 : Valid 8998919 ⟨602416,8998901,12,663⟩ ∧ Bounds ⟨602416,8998901,12,663⟩ := by
  refine useSegment (k := 8192) piece549 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece551 : Valid 9015303 ⟨603399,9015301,18,671⟩ ∧ Bounds ⟨603399,9015301,18,671⟩ := by
  refine useSegment (k := 8192) piece550 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece552 : Valid 9031687 ⟨604409,9031681,24,669⟩ ∧ Bounds ⟨604409,9031681,24,669⟩ := by
  refine useSegment (k := 8192) piece551 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece553 : Valid 9048071 ⟨605447,9048049,6,659⟩ ∧ Bounds ⟨605447,9048049,6,659⟩ := by
  refine useSegment (k := 8192) piece552 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece554 : Valid 9064455 ⟨606439,9064441,2,656⟩ ∧ Bounds ⟨606439,9064441,2,656⟩ := by
  refine useSegment (k := 8192) piece553 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece555 : Valid 9080839 ⟨607458,9080833,2,644⟩ ∧ Bounds ⟨607458,9080833,2,644⟩ := by
  refine useSegment (k := 8192) piece554 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece556 : Valid 9097223 ⟨608500,9097201,18,664⟩ ∧ Bounds ⟨608500,9097201,18,664⟩ := by
  refine useSegment (k := 8192) piece555 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece557 : Valid 9113607 ⟨609504,9113593,2,647⟩ ∧ Bounds ⟨609504,9113593,2,647⟩ := by
  refine useSegment (k := 8192) piece556 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece558 : Valid 9129991 ⟨610513,9129979,20,651⟩ ∧ Bounds ⟨610513,9129979,20,651⟩ := by
  refine useSegment (k := 8192) piece557 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece559 : Valid 9146375 ⟨611568,9146359,32,648⟩ ∧ Bounds ⟨611568,9146359,32,648⟩ := by
  refine useSegment (k := 8192) piece558 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece560 : Valid 9162759 ⟨612566,9162739,2,691⟩ ∧ Bounds ⟨612566,9162739,2,691⟩ := by
  refine useSegment (k := 8192) piece559 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece561 : Valid 9179143 ⟨613602,9179141,12,672⟩ ∧ Bounds ⟨613602,9179141,12,672⟩ := by
  refine useSegment (k := 8192) piece560 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece562 : Valid 9195527 ⟨614625,9195517,8,662⟩ ∧ Bounds ⟨614625,9195517,8,662⟩ := by
  refine useSegment (k := 8192) piece561 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece563 : Valid 9211911 ⟨615645,9211889,28,656⟩ ∧ Bounds ⟨615645,9211889,28,656⟩ := by
  refine useSegment (k := 8192) piece562 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece564 : Valid 9228295 ⟨616696,9228287,4,633⟩ ∧ Bounds ⟨616696,9228287,4,633⟩ := by
  refine useSegment (k := 8192) piece563 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece565 : Valid 9244679 ⟨617727,9244667,60,622⟩ ∧ Bounds ⟨617727,9244667,60,622⟩ := by
  refine useSegment (k := 8192) piece564 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece566 : Valid 9261063 ⟨618756,9261059,18,623⟩ ∧ Bounds ⟨618756,9261059,18,623⟩ := by
  refine useSegment (k := 8192) piece565 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece567 : Valid 9277447 ⟨619766,9277421,18,622⟩ ∧ Bounds ⟨619766,9277421,18,622⟩ := by
  refine useSegment (k := 8192) piece566 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece568 : Valid 9293831 ⟨620777,9293819,16,630⟩ ∧ Bounds ⟨620777,9293819,16,630⟩ := by
  refine useSegment (k := 8192) piece567 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece569 : Valid 9310215 ⟨621809,9310211,24,632⟩ ∧ Bounds ⟨621809,9310211,24,632⟩ := by
  refine useSegment (k := 8192) piece568 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece570 : Valid 9326599 ⟨622828,9326593,20,642⟩ ∧ Bounds ⟨622828,9326593,20,642⟩ := by
  refine useSegment (k := 8192) piece569 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece571 : Valid 9342983 ⟨623836,9342947,18,653⟩ ∧ Bounds ⟨623836,9342947,18,653⟩ := by
  refine useSegment (k := 8192) piece570 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece572 : Valid 9359367 ⟨624888,9359353,2,657⟩ ∧ Bounds ⟨624888,9359353,2,657⟩ := by
  refine useSegment (k := 8192) piece571 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece573 : Valid 9375751 ⟨625904,9375739,20,649⟩ ∧ Bounds ⟨625904,9375739,20,649⟩ := by
  refine useSegment (k := 8192) piece572 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece574 : Valid 9392135 ⟨626914,9392129,46,682⟩ ∧ Bounds ⟨626914,9392129,46,682⟩ := by
  refine useSegment (k := 8192) piece573 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece575 : Valid 9408519 ⟨627926,9408517,84,713⟩ ∧ Bounds ⟨627926,9408517,84,713⟩ := by
  refine useSegment (k := 8192) piece574 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece576 : Valid 9424903 ⟨628941,9424873,12,716⟩ ∧ Bounds ⟨628941,9424873,12,716⟩ := by
  refine useSegment (k := 8192) piece575 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece577 : Valid 9441287 ⟨629940,9441283,2,716⟩ ∧ Bounds ⟨629940,9441283,2,716⟩ := by
  refine useSegment (k := 8192) piece576 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece578 : Valid 9457671 ⟨630948,9457631,10,732⟩ ∧ Bounds ⟨630948,9457631,10,732⟩ := by
  refine useSegment (k := 8192) piece577 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece579 : Valid 9474055 ⟨631980,9474053,12,724⟩ ∧ Bounds ⟨631980,9474053,12,724⟩ := by
  refine useSegment (k := 8192) piece578 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece580 : Valid 9490439 ⟨632987,9490423,14,728⟩ ∧ Bounds ⟨632987,9490423,14,728⟩ := by
  refine useSegment (k := 8192) piece579 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece581 : Valid 9506823 ⟨634018,9506813,40,727⟩ ∧ Bounds ⟨634018,9506813,40,727⟩ := by
  refine useSegment (k := 8192) piece580 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece582 : Valid 9523207 ⟨635037,9523183,2,727⟩ ∧ Bounds ⟨635037,9523183,2,727⟩ := by
  refine useSegment (k := 8192) piece581 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece583 : Valid 9539591 ⟨636041,9539581,20,755⟩ ∧ Bounds ⟨636041,9539581,20,755⟩ := by
  refine useSegment (k := 8192) piece582 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece584 : Valid 9555975 ⟨637077,9555943,14,721⟩ ∧ Bounds ⟨637077,9555943,14,721⟩ := by
  refine useSegment (k := 8192) piece583 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece585 : Valid 9572359 ⟨638086,9572293,32,745⟩ ∧ Bounds ⟨638086,9572293,32,745⟩ := by
  refine useSegment (k := 8192) piece584 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece586 : Valid 9588743 ⟨639151,9588737,10,715⟩ ∧ Bounds ⟨639151,9588737,10,715⟩ := by
  refine useSegment (k := 8192) piece585 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece587 : Valid 9605127 ⟨640164,9605117,10,690⟩ ∧ Bounds ⟨640164,9605117,10,690⟩ := by
  refine useSegment (k := 8192) piece586 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece588 : Valid 9621511 ⟨641170,9621509,6,690⟩ ∧ Bounds ⟨641170,9621509,6,690⟩ := by
  refine useSegment (k := 8192) piece587 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece589 : Valid 9637895 ⟨642187,9637879,60,707⟩ ∧ Bounds ⟨642187,9637879,60,707⟩ := by
  refine useSegment (k := 8192) piece588 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece590 : Valid 9654279 ⟨643218,9654263,16,695⟩ ∧ Bounds ⟨643218,9654263,16,695⟩ := by
  refine useSegment (k := 8192) piece589 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece591 : Valid 9670663 ⟨644251,9670621,8,683⟩ ∧ Bounds ⟨644251,9670621,8,683⟩ := by
  refine useSegment (k := 8192) piece590 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece592 : Valid 9687047 ⟨645269,9687043,20,702⟩ ∧ Bounds ⟨645269,9687043,20,702⟩ := by
  refine useSegment (k := 8192) piece591 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece593 : Valid 9703431 ⟨646257,9703427,36,696⟩ ∧ Bounds ⟨646257,9703427,36,696⟩ := by
  refine useSegment (k := 8192) piece592 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece594 : Valid 9719815 ⟨647263,9719797,36,712⟩ ∧ Bounds ⟨647263,9719797,36,712⟩ := by
  refine useSegment (k := 8192) piece593 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece595 : Valid 9736199 ⟨648317,9736187,18,725⟩ ∧ Bounds ⟨648317,9736187,18,725⟩ := by
  refine useSegment (k := 8192) piece594 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece596 : Valid 9752583 ⟨649329,9752579,6,721⟩ ∧ Bounds ⟨649329,9752579,6,721⟩ := by
  refine useSegment (k := 8192) piece595 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece597 : Valid 9768967 ⟨650329,9768917,16,737⟩ ∧ Bounds ⟨650329,9768917,16,737⟩ := by
  refine useSegment (k := 8192) piece596 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece598 : Valid 9785351 ⟨651339,9785333,4,740⟩ ∧ Bounds ⟨651339,9785333,4,740⟩ := by
  refine useSegment (k := 8192) piece597 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece599 : Valid 9801735 ⟨652373,9801713,22,736⟩ ∧ Bounds ⟨652373,9801713,22,736⟩ := by
  refine useSegment (k := 8192) piece598 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece600 : Valid 9818119 ⟨653394,9818111,22,716⟩ ∧ Bounds ⟨653394,9818111,22,716⟩ := by
  refine useSegment (k := 8192) piece599 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece601 : Valid 9834503 ⟨654416,9834497,6,733⟩ ∧ Bounds ⟨654416,9834497,6,733⟩ := by
  refine useSegment (k := 8192) piece600 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece602 : Valid 9850887 ⟨655407,9850861,8,737⟩ ∧ Bounds ⟨655407,9850861,8,737⟩ := by
  refine useSegment (k := 8192) piece601 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece603 : Valid 9867271 ⟨656431,9867257,16,760⟩ ∧ Bounds ⟨656431,9867257,16,760⟩ := by
  refine useSegment (k := 8192) piece602 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece604 : Valid 9883655 ⟨657426,9883633,14,753⟩ ∧ Bounds ⟨657426,9883633,14,753⟩ := by
  refine useSegment (k := 8192) piece603 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece605 : Valid 9900039 ⟨658444,9899999,6,751⟩ ∧ Bounds ⟨658444,9899999,6,751⟩ := by
  refine useSegment (k := 8192) piece604 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece606 : Valid 9916423 ⟨659449,9916411,2,774⟩ ∧ Bounds ⟨659449,9916411,2,774⟩ := by
  refine useSegment (k := 8192) piece605 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece607 : Valid 9932807 ⟨660456,9932789,10,764⟩ ∧ Bounds ⟨660456,9932789,10,764⟩ := by
  refine useSegment (k := 8192) piece606 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece608 : Valid 9949191 ⟨661473,9949169,46,745⟩ ∧ Bounds ⟨661473,9949169,46,745⟩ := by
  refine useSegment (k := 8192) piece607 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece609 : Valid 9965575 ⟨662475,9965573,40,738⟩ ∧ Bounds ⟨662475,9965573,40,738⟩ := by
  refine useSegment (k := 8192) piece608 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece610 : Valid 9981959 ⟨663480,9981943,14,739⟩ ∧ Bounds ⟨663480,9981943,14,739⟩ := by
  refine useSegment (k := 8192) piece609 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece611 : Valid 9998343 ⟨664484,9998333,10,748⟩ ∧ Bounds ⟨664484,9998333,10,748⟩ := by
  refine useSegment (k := 8192) piece610 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece612 : Valid 10014727 ⟨665495,10014709,20,748⟩ ∧ Bounds ⟨665495,10014709,20,748⟩ := by
  refine useSegment (k := 8192) piece611 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece613 : Valid 10031111 ⟨666514,10031053,2,719⟩ ∧ Bounds ⟨666514,10031053,2,719⟩ := by
  refine useSegment (k := 8192) piece612 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece614 : Valid 10047495 ⟨667556,10047473,6,703⟩ ∧ Bounds ⟨667556,10047473,6,703⟩ := by
  refine useSegment (k := 8192) piece613 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece615 : Valid 10063879 ⟨668583,10063877,4,718⟩ ∧ Bounds ⟨668583,10063877,4,718⟩ := by
  refine useSegment (k := 8192) piece614 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece616 : Valid 10080263 ⟨669592,10080253,2,687⟩ ∧ Bounds ⟨669592,10080253,2,687⟩ := by
  refine useSegment (k := 8192) piece615 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece617 : Valid 10096647 ⟨670603,10096637,16,677⟩ ∧ Bounds ⟨670603,10096637,16,677⟩ := by
  refine useSegment (k := 8192) piece616 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece618 : Valid 10113031 ⟨671620,10113023,6,686⟩ ∧ Bounds ⟨671620,10113023,6,686⟩ := by
  refine useSegment (k := 8192) piece617 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece619 : Valid 10129415 ⟨672639,10129411,14,691⟩ ∧ Bounds ⟨672639,10129411,14,691⟩ := by
  refine useSegment (k := 8192) piece618 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece620 : Valid 10145799 ⟨673670,10145797,20,665⟩ ∧ Bounds ⟨673670,10145797,20,665⟩ := by
  refine useSegment (k := 8192) piece619 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece621 : Valid 10162183 ⟨674685,10162181,4,668⟩ ∧ Bounds ⟨674685,10162181,4,668⟩ := by
  refine useSegment (k := 8192) piece620 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece622 : Valid 10178567 ⟨675673,10178557,8,667⟩ ∧ Bounds ⟨675673,10178557,8,667⟩ := by
  refine useSegment (k := 8192) piece621 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece623 : Valid 10194951 ⟨676657,10194949,8,652⟩ ∧ Bounds ⟨676657,10194949,8,652⟩ := by
  refine useSegment (k := 8192) piece622 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece624 : Valid 10211335 ⟨677673,10211323,2,659⟩ ∧ Bounds ⟨677673,10211323,2,659⟩ := by
  refine useSegment (k := 8192) piece623 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece625 : Valid 10227719 ⟨678690,10227689,16,673⟩ ∧ Bounds ⟨678690,10227689,16,673⟩ := by
  refine useSegment (k := 8192) piece624 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece626 : Valid 10244103 ⟨679702,10244089,36,693⟩ ∧ Bounds ⟨679702,10244089,36,693⟩ := by
  refine useSegment (k := 8192) piece625 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece627 : Valid 10260487 ⟨680724,10260463,14,710⟩ ∧ Bounds ⟨680724,10260463,14,710⟩ := by
  refine useSegment (k := 8192) piece626 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece628 : Valid 10276871 ⟨681765,10276843,12,699⟩ ∧ Bounds ⟨681765,10276843,12,699⟩ := by
  refine useSegment (k := 8192) piece627 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece629 : Valid 10293255 ⟨682766,10293253,2,728⟩ ∧ Bounds ⟨682766,10293253,2,728⟩ := by
  refine useSegment (k := 8192) piece628 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece630 : Valid 10309639 ⟨683766,10309631,4,718⟩ ∧ Bounds ⟨683766,10309631,4,718⟩ := by
  refine useSegment (k := 8192) piece629 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece631 : Valid 10326023 ⟨684779,10326013,32,716⟩ ∧ Bounds ⟨684779,10326013,32,716⟩ := by
  refine useSegment (k := 8192) piece630 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece632 : Valid 10342407 ⟨685822,10342399,6,708⟩ ∧ Bounds ⟨685822,10342399,6,708⟩ := by
  refine useSegment (k := 8192) piece631 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece633 : Valid 10358791 ⟨686802,10358783,16,684⟩ ∧ Bounds ⟨686802,10358783,16,684⟩ := by
  refine useSegment (k := 8192) piece632 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece634 : Valid 10375175 ⟨687828,10375171,8,672⟩ ∧ Bounds ⟨687828,10375171,8,672⟩ := by
  refine useSegment (k := 8192) piece633 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece635 : Valid 10391559 ⟨688836,10391531,28,688⟩ ∧ Bounds ⟨688836,10391531,28,688⟩ := by
  refine useSegment (k := 8192) piece634 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece636 : Valid 10407943 ⟨689876,10407931,8,696⟩ ∧ Bounds ⟨689876,10407931,8,696⟩ := by
  refine useSegment (k := 8192) piece635 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece637 : Valid 10424327 ⟨690896,10424317,38,711⟩ ∧ Bounds ⟨690896,10424317,38,711⟩ := by
  refine useSegment (k := 8192) piece636 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece638 : Valid 10440711 ⟨691921,10440641,10,712⟩ ∧ Bounds ⟨691921,10440641,10,712⟩ := by
  refine useSegment (k := 8192) piece637 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece639 : Valid 10457095 ⟨692928,10457089,26,734⟩ ∧ Bounds ⟨692928,10457089,26,734⟩ := by
  refine useSegment (k := 8192) piece638 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece640 : Valid 10473479 ⟨693963,10473473,12,734⟩ ∧ Bounds ⟨693963,10473473,12,734⟩ := by
  refine useSegment (k := 8192) piece639 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece641 : Valid 10489863 ⟨694979,10489861,2,739⟩ ∧ Bounds ⟨694979,10489861,2,739⟩ := by
  refine useSegment (k := 8192) piece640 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece642 : Valid 10506247 ⟨695994,10506227,16,757⟩ ∧ Bounds ⟨695994,10506227,16,757⟩ := by
  refine useSegment (k := 8192) piece641 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece643 : Valid 10522631 ⟨697004,10522627,8,774⟩ ∧ Bounds ⟨697004,10522627,8,774⟩ := by
  refine useSegment (k := 8192) piece642 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece644 : Valid 10539015 ⟨698007,10539013,6,786⟩ ∧ Bounds ⟨698007,10539013,6,786⟩ := by
  refine useSegment (k := 8192) piece643 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece645 : Valid 10555399 ⟨699033,10555387,14,775⟩ ∧ Bounds ⟨699033,10555387,14,775⟩ := by
  refine useSegment (k := 8192) piece644 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece646 : Valid 10571783 ⟨700065,10571779,2,764⟩ ∧ Bounds ⟨700065,10571779,2,764⟩ := by
  refine useSegment (k := 8192) piece645 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece647 : Valid 10588167 ⟨701058,10588163,34,776⟩ ∧ Bounds ⟨701058,10588163,34,776⟩ := by
  refine useSegment (k := 8192) piece646 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece648 : Valid 10604551 ⟨702059,10604543,24,759⟩ ∧ Bounds ⟨702059,10604543,24,759⟩ := by
  refine useSegment (k := 8192) piece647 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece649 : Valid 10620935 ⟨703065,10620923,10,753⟩ ∧ Bounds ⟨703065,10620923,10,753⟩ := by
  refine useSegment (k := 8192) piece648 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece650 : Valid 10637319 ⟨704085,10637317,14,751⟩ ∧ Bounds ⟨704085,10637317,14,751⟩ := by
  refine useSegment (k := 8192) piece649 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece651 : Valid 10653703 ⟨705108,10653691,8,760⟩ ∧ Bounds ⟨705108,10653691,8,760⟩ := by
  refine useSegment (k := 8192) piece650 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece652 : Valid 10670087 ⟨706125,10670071,2,766⟩ ∧ Bounds ⟨706125,10670071,2,766⟩ := by
  refine useSegment (k := 8192) piece651 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece653 : Valid 10686471 ⟨707170,10686463,2,727⟩ ∧ Bounds ⟨707170,10686463,2,727⟩ := by
  refine useSegment (k := 8192) piece652 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece654 : Valid 10702855 ⟨708187,10702849,12,751⟩ ∧ Bounds ⟨708187,10702849,12,751⟩ := by
  refine useSegment (k := 8192) piece653 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece655 : Valid 10719239 ⟨709234,10719227,10,743⟩ ∧ Bounds ⟨709234,10719227,10,743⟩ := by
  refine useSegment (k := 8192) piece654 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece656 : Valid 10735623 ⟨710212,10735603,2,746⟩ ∧ Bounds ⟨710212,10735603,2,746⟩ := by
  refine useSegment (k := 8192) piece655 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece657 : Valid 10752007 ⟨711234,10751987,6,733⟩ ∧ Bounds ⟨711234,10751987,6,733⟩ := by
  refine useSegment (k := 8192) piece656 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece658 : Valid 10768391 ⟨712223,10768319,6,706⟩ ∧ Bounds ⟨712223,10768319,6,706⟩ := by
  refine useSegment (k := 8192) piece657 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece659 : Valid 10784775 ⟨713224,10784759,12,719⟩ ∧ Bounds ⟨713224,10784759,12,719⟩ := by
  refine useSegment (k := 8192) piece658 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece660 : Valid 10801159 ⟨714226,10801111,18,704⟩ ∧ Bounds ⟨714226,10801111,18,704⟩ := by
  refine useSegment (k := 8192) piece659 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece661 : Valid 10817543 ⟨715245,10817531,12,681⟩ ∧ Bounds ⟨715245,10817531,12,681⟩ := by
  refine useSegment (k := 8192) piece660 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece662 : Valid 10833927 ⟨716238,10833919,2,677⟩ ∧ Bounds ⟨716238,10833919,2,677⟩ := by
  refine useSegment (k := 8192) piece661 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece663 : Valid 10850311 ⟨717283,10850309,10,713⟩ ∧ Bounds ⟨717283,10850309,10,713⟩ := by
  refine useSegment (k := 8192) piece662 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece664 : Valid 10866695 ⟨718295,10866683,12,723⟩ ∧ Bounds ⟨718295,10866683,12,723⟩ := by
  refine useSegment (k := 8192) piece663 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece665 : Valid 10883079 ⟨719276,10883051,54,720⟩ ∧ Bounds ⟨719276,10883051,54,720⟩ := by
  refine useSegment (k := 8192) piece664 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece666 : Valid 10899463 ⟨720306,10899451,8,700⟩ ∧ Bounds ⟨720306,10899451,8,700⟩ := by
  refine useSegment (k := 8192) piece665 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece667 : Valid 10915847 ⟨721305,10915843,12,705⟩ ∧ Bounds ⟨721305,10915843,12,705⟩ := by
  refine useSegment (k := 8192) piece666 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece668 : Valid 10932231 ⟨722330,10932227,4,713⟩ ∧ Bounds ⟨722330,10932227,4,713⟩ := by
  refine useSegment (k := 8192) piece667 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece669 : Valid 10948615 ⟨723360,10948601,12,702⟩ ∧ Bounds ⟨723360,10948601,12,702⟩ := by
  refine useSegment (k := 8192) piece668 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece670 : Valid 10964999 ⟨724381,10964981,28,689⟩ ∧ Bounds ⟨724381,10964981,28,689⟩ := by
  refine useSegment (k := 8192) piece669 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece671 : Valid 10981383 ⟨725370,10981379,18,696⟩ ∧ Bounds ⟨725370,10981379,18,696⟩ := by
  refine useSegment (k := 8192) piece670 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece672 : Valid 10997767 ⟨726382,10997761,14,684⟩ ∧ Bounds ⟨726382,10997761,14,684⟩ := by
  refine useSegment (k := 8192) piece671 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece673 : Valid 11014151 ⟨727380,11014141,2,659⟩ ∧ Bounds ⟨727380,11014141,2,659⟩ := by
  refine useSegment (k := 8192) piece672 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece674 : Valid 11030535 ⟨728374,11030531,34,656⟩ ∧ Bounds ⟨728374,11030531,34,656⟩ := by
  refine useSegment (k := 8192) piece673 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece675 : Valid 11046919 ⟨729394,11046913,2,686⟩ ∧ Bounds ⟨729394,11046913,2,686⟩ := by
  refine useSegment (k := 8192) piece674 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece676 : Valid 11063303 ⟨730419,11063287,8,691⟩ ∧ Bounds ⟨730419,11063287,8,691⟩ := by
  refine useSegment (k := 8192) piece675 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece677 : Valid 11079687 ⟨731447,11079659,36,704⟩ ∧ Bounds ⟨731447,11079659,36,704⟩ := by
  refine useSegment (k := 8192) piece676 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece678 : Valid 11096071 ⟨732458,11096023,6,672⟩ ∧ Bounds ⟨732458,11096023,6,672⟩ := by
  refine useSegment (k := 8192) piece677 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece679 : Valid 11112455 ⟨733486,11112449,16,687⟩ ∧ Bounds ⟨733486,11112449,16,687⟩ := by
  refine useSegment (k := 8192) piece678 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece680 : Valid 11128839 ⟨734454,11128811,40,739⟩ ∧ Bounds ⟨734454,11128811,40,739⟩ := by
  refine useSegment (k := 8192) piece679 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece681 : Valid 11145223 ⟨735460,11145221,34,739⟩ ∧ Bounds ⟨735460,11145221,34,739⟩ := by
  refine useSegment (k := 8192) piece680 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece682 : Valid 11161607 ⟨736483,11161603,14,729⟩ ∧ Bounds ⟨736483,11161603,14,729⟩ := by
  refine useSegment (k := 8192) piece681 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece683 : Valid 11177991 ⟨737522,11177987,36,719⟩ ∧ Bounds ⟨737522,11177987,36,719⟩ := by
  refine useSegment (k := 8192) piece682 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece684 : Valid 11194375 ⟨738539,11194367,6,732⟩ ∧ Bounds ⟨738539,11194367,6,732⟩ := by
  refine useSegment (k := 8192) piece683 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece685 : Valid 11210759 ⟨739530,11210737,14,721⟩ ∧ Bounds ⟨739530,11210737,14,721⟩ := by
  refine useSegment (k := 8192) piece684 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece686 : Valid 11227143 ⟨740531,11227133,4,754⟩ ∧ Bounds ⟨740531,11227133,4,754⟩ := by
  refine useSegment (k := 8192) piece685 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece687 : Valid 11243527 ⟨741534,11243509,42,735⟩ ∧ Bounds ⟨741534,11243509,42,735⟩ := by
  refine useSegment (k := 8192) piece686 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece688 : Valid 11259911 ⟨742543,11259907,6,719⟩ ∧ Bounds ⟨742543,11259907,6,719⟩ := by
  refine useSegment (k := 8192) piece687 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece689 : Valid 11276295 ⟨743548,11276269,8,757⟩ ∧ Bounds ⟨743548,11276269,8,757⟩ := by
  refine useSegment (k := 8192) piece688 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece690 : Valid 11292679 ⟨744559,11292647,10,757⟩ ∧ Bounds ⟨744559,11292647,10,757⟩ := by
  refine useSegment (k := 8192) piece689 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece691 : Valid 11309063 ⟨745542,11309057,24,753⟩ ∧ Bounds ⟨745542,11309057,24,753⟩ := by
  refine useSegment (k := 8192) piece690 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece692 : Valid 11325447 ⟨746568,11325437,16,760⟩ ∧ Bounds ⟨746568,11325437,16,760⟩ := by
  refine useSegment (k := 8192) piece691 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece693 : Valid 11341831 ⟨747555,11341807,20,787⟩ ∧ Bounds ⟨747555,11341807,20,787⟩ := by
  refine useSegment (k := 8192) piece692 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece694 : Valid 11358215 ⟨748582,11358211,2,779⟩ ∧ Bounds ⟨748582,11358211,2,779⟩ := by
  refine useSegment (k := 8192) piece693 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece695 : Valid 11374599 ⟨749573,11374579,30,781⟩ ∧ Bounds ⟨749573,11374579,30,781⟩ := by
  refine useSegment (k := 8192) piece694 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece696 : Valid 11390983 ⟨750559,11390971,8,747⟩ ∧ Bounds ⟨750559,11390971,8,747⟩ := by
  refine useSegment (k := 8192) piece695 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece697 : Valid 11407367 ⟨751581,11407343,6,761⟩ ∧ Bounds ⟨751581,11407343,6,761⟩ := by
  refine useSegment (k := 8192) piece696 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece698 : Valid 11423751 ⟨752591,11423749,2,764⟩ ∧ Bounds ⟨752591,11423749,2,764⟩ := by
  refine useSegment (k := 8192) piece697 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece699 : Valid 11440135 ⟨753582,11440127,30,760⟩ ∧ Bounds ⟨753582,11440127,30,760⟩ := by
  refine useSegment (k := 8192) piece698 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece700 : Valid 11456519 ⟨754601,11456513,4,760⟩ ∧ Bounds ⟨754601,11456513,4,760⟩ := by
  refine useSegment (k := 8192) piece699 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece701 : Valid 11472903 ⟨755644,11472889,2,763⟩ ∧ Bounds ⟨755644,11472889,2,763⟩ := by
  refine useSegment (k := 8192) piece700 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece702 : Valid 11489287 ⟨756626,11489279,12,782⟩ ∧ Bounds ⟨756626,11489279,12,782⟩ := by
  refine useSegment (k := 8192) piece701 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece703 : Valid 11505671 ⟨757647,11505667,38,778⟩ ∧ Bounds ⟨757647,11505667,38,778⟩ := by
  refine useSegment (k := 8192) piece702 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece704 : Valid 11522055 ⟨758621,11522053,6,793⟩ ∧ Bounds ⟨758621,11522053,6,793⟩ := by
  refine useSegment (k := 8192) piece703 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece705 : Valid 11538439 ⟨759660,11538437,16,816⟩ ∧ Bounds ⟨759660,11538437,16,816⟩ := by
  refine useSegment (k := 8192) piece704 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece706 : Valid 11554823 ⟨760696,11554819,6,790⟩ ∧ Bounds ⟨760696,11554819,6,790⟩ := by
  refine useSegment (k := 8192) piece705 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece707 : Valid 11571207 ⟨761692,11571199,12,789⟩ ∧ Bounds ⟨761692,11571199,12,789⟩ := by
  refine useSegment (k := 8192) piece706 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece708 : Valid 11587591 ⟨762702,11587577,10,800⟩ ∧ Bounds ⟨762702,11587577,10,800⟩ := by
  refine useSegment (k := 8192) piece707 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece709 : Valid 11603975 ⟨763707,11603953,6,779⟩ ∧ Bounds ⟨763707,11603953,6,779⟩ := by
  refine useSegment (k := 8192) piece708 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece710 : Valid 11620359 ⟨764765,11620351,12,788⟩ ∧ Bounds ⟨764765,11620351,12,788⟩ := by
  refine useSegment (k := 8192) piece709 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece711 : Valid 11636743 ⟨765748,11636741,42,761⟩ ∧ Bounds ⟨765748,11636741,42,761⟩ := by
  refine useSegment (k := 8192) piece710 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece712 : Valid 11653127 ⟨766759,11653121,34,783⟩ ∧ Bounds ⟨766759,11653121,34,783⟩ := by
  refine useSegment (k := 8192) piece711 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece713 : Valid 11669511 ⟨767767,11669509,6,772⟩ ∧ Bounds ⟨767767,11669509,6,772⟩ := by
  refine useSegment (k := 8192) piece712 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece714 : Valid 11685895 ⟨768752,11685871,12,778⟩ ∧ Bounds ⟨768752,11685871,12,778⟩ := by
  refine useSegment (k := 8192) piece713 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece715 : Valid 11702279 ⟨769779,11702267,4,789⟩ ∧ Bounds ⟨769779,11702267,4,789⟩ := by
  refine useSegment (k := 8192) piece714 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece716 : Valid 11718663 ⟨770776,11718647,16,783⟩ ∧ Bounds ⟨770776,11718647,16,783⟩ := by
  refine useSegment (k := 8192) piece715 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece717 : Valid 11735047 ⟨771778,11735039,6,773⟩ ∧ Bounds ⟨771778,11735039,6,773⟩ := by
  refine useSegment (k := 8192) piece716 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece718 : Valid 11751431 ⟨772793,11751419,58,797⟩ ∧ Bounds ⟨772793,11751419,58,797⟩ := by
  refine useSegment (k := 8192) piece717 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece719 : Valid 11767815 ⟨773774,11767807,6,791⟩ ∧ Bounds ⟨773774,11767807,6,791⟩ := by
  refine useSegment (k := 8192) piece718 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece720 : Valid 11784199 ⟨774795,11784197,24,762⟩ ∧ Bounds ⟨774795,11784197,24,762⟩ := by
  refine useSegment (k := 8192) piece719 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece721 : Valid 11800583 ⟨775812,11800573,2,776⟩ ∧ Bounds ⟨775812,11800573,2,776⟩ := by
  refine useSegment (k := 8192) piece720 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece722 : Valid 11816967 ⟨776820,11816951,10,779⟩ ∧ Bounds ⟨776820,11816951,10,779⟩ := by
  refine useSegment (k := 8192) piece721 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece723 : Valid 11833351 ⟨777823,11833337,18,788⟩ ∧ Bounds ⟨777823,11833337,18,788⟩ := by
  refine useSegment (k := 8192) piece722 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece724 : Valid 11849735 ⟨778801,11849723,10,802⟩ ∧ Bounds ⟨778801,11849723,10,802⟩ := by
  refine useSegment (k := 8192) piece723 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece725 : Valid 11866119 ⟨779833,11866109,28,801⟩ ∧ Bounds ⟨779833,11866109,28,801⟩ := by
  refine useSegment (k := 8192) piece724 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece726 : Valid 11882503 ⟨780839,11882483,6,811⟩ ∧ Bounds ⟨780839,11882483,6,811⟩ := by
  refine useSegment (k := 8192) piece725 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece727 : Valid 11898887 ⟨781836,11898881,4,805⟩ ∧ Bounds ⟨781836,11898881,4,805⟩ := by
  refine useSegment (k := 8192) piece726 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece728 : Valid 11915271 ⟨782838,11915269,6,815⟩ ∧ Bounds ⟨782838,11915269,6,815⟩ := by
  refine useSegment (k := 8192) piece727 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece729 : Valid 11931655 ⟨783853,11931613,60,804⟩ ∧ Bounds ⟨783853,11931613,60,804⟩ := by
  refine useSegment (k := 8192) piece728 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece730 : Valid 11948039 ⟨784871,11948021,28,801⟩ ∧ Bounds ⟨784871,11948021,28,801⟩ := by
  refine useSegment (k := 8192) piece729 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece731 : Valid 11964423 ⟨785897,11964409,12,793⟩ ∧ Bounds ⟨785897,11964409,12,793⟩ := by
  refine useSegment (k := 8192) piece730 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece732 : Valid 11980807 ⟨786879,11980783,2,796⟩ ∧ Bounds ⟨786879,11980783,2,796⟩ := by
  refine useSegment (k := 8192) piece731 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece733 : Valid 11997191 ⟨787898,11997179,22,805⟩ ∧ Bounds ⟨787898,11997179,22,805⟩ := by
  refine useSegment (k := 8192) piece732 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece734 : Valid 12013575 ⟨788889,12013571,18,757⟩ ∧ Bounds ⟨788889,12013571,18,757⟩ := by
  refine useSegment (k := 8192) piece733 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece735 : Valid 12029959 ⟨789885,12029957,6,746⟩ ∧ Bounds ⟨789885,12029957,6,746⟩ := by
  refine useSegment (k := 8192) piece734 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece736 : Valid 12046343 ⟨790878,12046337,36,715⟩ ∧ Bounds ⟨790878,12046337,36,715⟩ := by
  refine useSegment (k := 8192) piece735 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece737 : Valid 12062727 ⟨791909,12062719,2,705⟩ ∧ Bounds ⟨791909,12062719,2,705⟩ := by
  refine useSegment (k := 8192) piece736 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece738 : Valid 12079111 ⟨792905,12079103,34,700⟩ ∧ Bounds ⟨792905,12079103,34,700⟩ := by
  refine useSegment (k := 8192) piece737 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece739 : Valid 12095495 ⟨793879,12095491,14,717⟩ ∧ Bounds ⟨793879,12095491,14,717⟩ := by
  refine useSegment (k := 8192) piece738 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece740 : Valid 12111879 ⟨794890,12111877,18,737⟩ ∧ Bounds ⟨794890,12111877,18,737⟩ := by
  refine useSegment (k := 8192) piece739 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece741 : Valid 12128263 ⟨795903,12128261,4,766⟩ ∧ Bounds ⟨795903,12128261,4,766⟩ := by
  refine useSegment (k := 8192) piece740 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece742 : Valid 12144647 ⟨796918,12144637,6,723⟩ ∧ Bounds ⟨796918,12144637,6,723⟩ := by
  refine useSegment (k := 8192) piece741 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece743 : Valid 12161031 ⟨797917,12161029,2,706⟩ ∧ Bounds ⟨797917,12161029,2,706⟩ := by
  refine useSegment (k := 8192) piece742 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece744 : Valid 12177415 ⟨798914,12177413,4,738⟩ ∧ Bounds ⟨798914,12177413,4,738⟩ := by
  refine useSegment (k := 8192) piece743 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece745 : Valid 12193799 ⟨799910,12193793,6,759⟩ ∧ Bounds ⟨799910,12193793,6,759⟩ := by
  refine useSegment (k := 8192) piece744 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece746 : Valid 12210183 ⟨800906,12210181,8,751⟩ ∧ Bounds ⟨800906,12210181,8,751⟩ := by
  refine useSegment (k := 8192) piece745 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece747 : Valid 12226567 ⟨801921,12226561,12,731⟩ ∧ Bounds ⟨801921,12226561,12,731⟩ := by
  refine useSegment (k := 8192) piece746 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece748 : Valid 12242951 ⟨802934,12242939,6,714⟩ ∧ Bounds ⟨802934,12242939,6,714⟩ := by
  refine useSegment (k := 8192) piece747 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece749 : Valid 12259335 ⟨803931,12259333,26,714⟩ ∧ Bounds ⟨803931,12259333,26,714⟩ := by
  refine useSegment (k := 8192) piece748 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece750 : Valid 12275719 ⟨804935,12275707,30,712⟩ ∧ Bounds ⟨804935,12275707,30,712⟩ := by
  refine useSegment (k := 8192) piece749 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece751 : Valid 12292103 ⟨805937,12292099,18,729⟩ ∧ Bounds ⟨805937,12292099,18,729⟩ := by
  refine useSegment (k := 8192) piece750 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece752 : Valid 12308487 ⟨806958,12308467,14,723⟩ ∧ Bounds ⟨806958,12308467,14,723⟩ := by
  refine useSegment (k := 8192) piece751 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece753 : Valid 12324871 ⟨807987,12324859,18,700⟩ ∧ Bounds ⟨807987,12324859,18,700⟩ := by
  refine useSegment (k := 8192) piece752 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece754 : Valid 12341255 ⟨808954,12341237,16,721⟩ ∧ Bounds ⟨808954,12341237,16,721⟩ := by
  refine useSegment (k := 8192) piece753 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece755 : Valid 12357639 ⟨809971,12357629,22,698⟩ ∧ Bounds ⟨809971,12357629,22,698⟩ := by
  refine useSegment (k := 8192) piece754 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece756 : Valid 12374023 ⟨811010,12374009,22,693⟩ ∧ Bounds ⟨811010,12374009,22,693⟩ := by
  refine useSegment (k := 8192) piece755 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece757 : Valid 12390407 ⟨812000,12390403,2,678⟩ ∧ Bounds ⟨812000,12390403,2,678⟩ := by
  refine useSegment (k := 8192) piece756 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece758 : Valid 12406791 ⟨813012,12406781,4,667⟩ ∧ Bounds ⟨813012,12406781,4,667⟩ := by
  refine useSegment (k := 8192) piece757 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece759 : Valid 12423175 ⟨814046,12423167,6,699⟩ ∧ Bounds ⟨814046,12423167,6,699⟩ := by
  refine useSegment (k := 8192) piece758 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece760 : Valid 12439559 ⟨815024,12439549,8,679⟩ ∧ Bounds ⟨815024,12439549,8,679⟩ := by
  refine useSegment (k := 8192) piece759 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece761 : Valid 12455943 ⟨816033,12455921,22,669⟩ ∧ Bounds ⟨816033,12455921,22,669⟩ := by
  refine useSegment (k := 8192) piece760 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece762 : Valid 12472327 ⟨817024,12472319,18,647⟩ ∧ Bounds ⟨817024,12472319,18,647⟩ := by
  refine useSegment (k := 8192) piece761 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece763 : Valid 12488711 ⟨818039,12488689,32,634⟩ ∧ Bounds ⟨818039,12488689,32,634⟩ := by
  refine useSegment (k := 8192) piece762 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece764 : Valid 12505095 ⟨818996,12505093,2,646⟩ ∧ Bounds ⟨818996,12505093,2,646⟩ := by
  refine useSegment (k := 8192) piece763 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece765 : Valid 12521479 ⟨820028,12521473,26,680⟩ ∧ Bounds ⟨820028,12521473,26,680⟩ := by
  refine useSegment (k := 8192) piece764 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece766 : Valid 12537863 ⟨821006,12537827,18,680⟩ ∧ Bounds ⟨821006,12537827,18,680⟩ := by
  refine useSegment (k := 8192) piece765 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece767 : Valid 12554247 ⟨822020,12554233,12,701⟩ ∧ Bounds ⟨822020,12554233,12,701⟩ := by
  refine useSegment (k := 8192) piece766 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece768 : Valid 12570631 ⟨823000,12570619,66,687⟩ ∧ Bounds ⟨823000,12570619,66,687⟩ := by
  refine useSegment (k := 8192) piece767 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece769 : Valid 12587015 ⟨824007,12587009,12,679⟩ ∧ Bounds ⟨824007,12587009,12,679⟩ := by
  refine useSegment (k := 8192) piece768 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece770 : Valid 12603399 ⟨825014,12603373,12,687⟩ ∧ Bounds ⟨825014,12603373,12,687⟩ := by
  refine useSegment (k := 8192) piece769 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece771 : Valid 12619783 ⟨826031,12619757,36,688⟩ ∧ Bounds ⟨826031,12619757,36,688⟩ := by
  refine useSegment (k := 8192) piece770 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece772 : Valid 12636167 ⟨827036,12636163,14,682⟩ ∧ Bounds ⟨827036,12636163,14,682⟩ := by
  refine useSegment (k := 8192) piece771 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece773 : Valid 12652551 ⟨828032,12652517,6,694⟩ ∧ Bounds ⟨828032,12652517,6,694⟩ := by
  refine useSegment (k := 8192) piece772 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece774 : Valid 12668935 ⟨829008,12668933,12,702⟩ ∧ Bounds ⟨829008,12668933,12,702⟩ := by
  refine useSegment (k := 8192) piece773 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece775 : Valid 12685319 ⟨830034,12685313,10,707⟩ ∧ Bounds ⟨830034,12685313,10,707⟩ := by
  refine useSegment (k := 8192) piece774 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece776 : Valid 12701703 ⟨831034,12701701,18,693⟩ ∧ Bounds ⟨831034,12701701,18,693⟩ := by
  refine useSegment (k := 8192) piece775 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece777 : Valid 12718087 ⟨832063,12718063,2,689⟩ ∧ Bounds ⟨832063,12718063,2,689⟩ := by
  refine useSegment (k := 8192) piece776 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece778 : Valid 12734471 ⟨833065,12734467,14,694⟩ ∧ Bounds ⟨833065,12734467,14,694⟩ := by
  refine useSegment (k := 8192) piece777 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece779 : Valid 12750855 ⟨834075,12750851,10,636⟩ ∧ Bounds ⟨834075,12750851,10,636⟩ := by
  refine useSegment (k := 8192) piece778 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece780 : Valid 12767239 ⟨835079,12767233,14,640⟩ ∧ Bounds ⟨835079,12767233,14,640⟩ := by
  refine useSegment (k := 8192) piece779 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece781 : Valid 12783623 ⟨836095,12783593,22,616⟩ ∧ Bounds ⟨836095,12783593,22,616⟩ := by
  refine useSegment (k := 8192) piece780 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece782 : Valid 12800007 ⟨837098,12799987,6,604⟩ ∧ Bounds ⟨837098,12799987,6,604⟩ := by
  refine useSegment (k := 8192) piece781 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece783 : Valid 12816391 ⟨838090,12816389,16,575⟩ ∧ Bounds ⟨838090,12816389,16,575⟩ := by
  refine useSegment (k := 8192) piece782 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece784 : Valid 12832775 ⟨839104,12832759,18,586⟩ ∧ Bounds ⟨839104,12832759,18,586⟩ := by
  refine useSegment (k := 8192) piece783 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece785 : Valid 12849159 ⟨840110,12849139,18,601⟩ ∧ Bounds ⟨840110,12849139,18,601⟩ := by
  refine useSegment (k := 8192) piece784 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece786 : Valid 12865543 ⟨841123,12865537,18,606⟩ ∧ Bounds ⟨841123,12865537,18,606⟩ := by
  refine useSegment (k := 8192) piece785 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece787 : Valid 12881927 ⟨842102,12881923,6,621⟩ ∧ Bounds ⟨842102,12881923,6,621⟩ := by
  refine useSegment (k := 8192) piece786 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece788 : Valid 12898311 ⟨843093,12898307,18,630⟩ ∧ Bounds ⟨843093,12898307,18,630⟩ := by
  refine useSegment (k := 8192) piece787 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece789 : Valid 12914695 ⟨844077,12914659,8,633⟩ ∧ Bounds ⟨844077,12914659,8,633⟩ := by
  refine useSegment (k := 8192) piece788 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece790 : Valid 12931079 ⟨845061,12931073,24,655⟩ ∧ Bounds ⟨845061,12931073,24,655⟩ := by
  refine useSegment (k := 8192) piece789 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece791 : Valid 12947463 ⟨846056,12947461,18,662⟩ ∧ Bounds ⟨846056,12947461,18,662⟩ := by
  refine useSegment (k := 8192) piece790 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece792 : Valid 12963847 ⟨847039,12963817,44,685⟩ ∧ Bounds ⟨847039,12963817,44,685⟩ := by
  refine useSegment (k := 8192) piece791 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece793 : Valid 12980231 ⟨848031,12980221,32,688⟩ ∧ Bounds ⟨848031,12980221,32,688⟩ := by
  refine useSegment (k := 8192) piece792 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece794 : Valid 12996615 ⟨849029,12996559,12,662⟩ ∧ Bounds ⟨849029,12996559,12,662⟩ := by
  refine useSegment (k := 8192) piece793 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece795 : Valid 13012999 ⟨850045,13012969,26,675⟩ ∧ Bounds ⟨850045,13012969,26,675⟩ := by
  refine useSegment (k := 8192) piece794 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece796 : Valid 13029383 ⟨851046,13029377,6,688⟩ ∧ Bounds ⟨851046,13029377,6,688⟩ := by
  refine useSegment (k := 8192) piece795 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece797 : Valid 13045767 ⟨852023,13045759,8,680⟩ ∧ Bounds ⟨852023,13045759,8,680⟩ := by
  refine useSegment (k := 8192) piece796 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece798 : Valid 13062151 ⟨853007,13062107,18,684⟩ ∧ Bounds ⟨853007,13062107,18,684⟩ := by
  refine useSegment (k := 8192) piece797 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece799 : Valid 13078535 ⟨854003,13078531,12,679⟩ ∧ Bounds ⟨854003,13078531,12,679⟩ := by
  refine useSegment (k := 8192) piece798 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece800 : Valid 13094919 ⟨854964,13094909,12,665⟩ ∧ Bounds ⟨854964,13094909,12,665⟩ := by
  refine useSegment (k := 8192) piece799 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece801 : Valid 13111303 ⟨855979,13111291,2,642⟩ ∧ Bounds ⟨855979,13111291,2,642⟩ := by
  refine useSegment (k := 8192) piece800 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece802 : Valid 13127687 ⟨856976,13127683,12,635⟩ ∧ Bounds ⟨856976,13127683,12,635⟩ := by
  refine useSegment (k := 8192) piece801 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece803 : Valid 13144071 ⟨857987,13144057,6,618⟩ ∧ Bounds ⟨857987,13144057,6,618⟩ := by
  refine useSegment (k := 8192) piece802 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece804 : Valid 13160455 ⟨858968,13160447,18,605⟩ ∧ Bounds ⟨858968,13160447,18,605⟩ := by
  refine useSegment (k := 8192) piece803 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece805 : Valid 13176839 ⟨859963,13176781,32,630⟩ ∧ Bounds ⟨859963,13176781,32,630⟩ := by
  refine useSegment (k := 8192) piece804 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece806 : Valid 13193223 ⟨860978,13193221,12,634⟩ ∧ Bounds ⟨860978,13193221,12,634⟩ := by
  refine useSegment (k := 8192) piece805 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece807 : Valid 13209607 ⟨861983,13209593,4,634⟩ ∧ Bounds ⟨861983,13209593,4,634⟩ := by
  refine useSegment (k := 8192) piece806 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece808 : Valid 13225991 ⟨862988,13225987,6,646⟩ ∧ Bounds ⟨862988,13225987,6,646⟩ := by
  refine useSegment (k := 8192) piece807 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece809 : Valid 13242375 ⟨863977,13242367,20,601⟩ ∧ Bounds ⟨863977,13242367,20,601⟩ := by
  refine useSegment (k := 8192) piece808 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece810 : Valid 13258759 ⟨864961,13258757,30,619⟩ ∧ Bounds ⟨864961,13258757,30,619⟩ := by
  refine useSegment (k := 8192) piece809 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece811 : Valid 13275143 ⟨865970,13275131,10,636⟩ ∧ Bounds ⟨865970,13275131,10,636⟩ := by
  refine useSegment (k := 8192) piece810 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece812 : Valid 13291527 ⟨866959,13291519,8,618⟩ ∧ Bounds ⟨866959,13291519,8,618⟩ := by
  refine useSegment (k := 8192) piece811 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece813 : Valid 13307911 ⟨867966,13307893,2,634⟩ ∧ Bounds ⟨867966,13307893,2,634⟩ := by
  refine useSegment (k := 8192) piece812 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece814 : Valid 13324295 ⟨868975,13324271,24,607⟩ ∧ Bounds ⟨868975,13324271,24,607⟩ := by
  refine useSegment (k := 8192) piece813 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece815 : Valid 13340679 ⟨869963,13340671,2,621⟩ ∧ Bounds ⟨869963,13340671,2,621⟩ := by
  refine useSegment (k := 8192) piece814 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece816 : Valid 13357063 ⟨870967,13357051,2,607⟩ ∧ Bounds ⟨870967,13357051,2,607⟩ := by
  refine useSegment (k := 8192) piece815 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece817 : Valid 13373447 ⟨871966,13373443,14,605⟩ ∧ Bounds ⟨871966,13373443,14,605⟩ := by
  refine useSegment (k := 8192) piece816 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece818 : Valid 13389831 ⟨872972,13389823,36,594⟩ ∧ Bounds ⟨872972,13389823,36,594⟩ := by
  refine useSegment (k := 8192) piece817 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece819 : Valid 13406215 ⟨873978,13406213,10,601⟩ ∧ Bounds ⟨873978,13406213,10,601⟩ := by
  refine useSegment (k := 8192) piece818 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece820 : Valid 13422599 ⟨874945,13422581,48,602⟩ ∧ Bounds ⟨874945,13422581,48,602⟩ := by
  refine useSegment (k := 8192) piece819 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece821 : Valid 13438983 ⟨875966,13438979,6,618⟩ ∧ Bounds ⟨875966,13438979,6,618⟩ := by
  refine useSegment (k := 8192) piece820 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece822 : Valid 13455367 ⟨876932,13455349,8,623⟩ ∧ Bounds ⟨876932,13455349,8,623⟩ := by
  refine useSegment (k := 8192) piece821 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece823 : Valid 13471751 ⟨877923,13471729,2,626⟩ ∧ Bounds ⟨877923,13471729,2,626⟩ := by
  refine useSegment (k := 8192) piece822 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece824 : Valid 13488135 ⟨878926,13488127,54,632⟩ ∧ Bounds ⟨878926,13488127,54,632⟩ := by
  refine useSegment (k := 8192) piece823 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece825 : Valid 13504519 ⟨879916,13504507,14,647⟩ ∧ Bounds ⟨879916,13504507,14,647⟩ := by
  refine useSegment (k := 8192) piece824 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece826 : Valid 13520903 ⟨880903,13520893,6,670⟩ ∧ Bounds ⟨880903,13520893,6,670⟩ := by
  refine useSegment (k := 8192) piece825 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece827 : Valid 13537287 ⟨881890,13537261,14,670⟩ ∧ Bounds ⟨881890,13537261,14,670⟩ := by
  refine useSegment (k := 8192) piece826 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece828 : Valid 13553671 ⟨882884,13553633,4,639⟩ ∧ Bounds ⟨882884,13553633,4,639⟩ := by
  refine useSegment (k := 8192) piece827 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece829 : Valid 13570055 ⟨883878,13570049,18,618⟩ ∧ Bounds ⟨883878,13570049,18,618⟩ := by
  refine useSegment (k := 8192) piece828 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece830 : Valid 13586439 ⟨884874,13586423,12,602⟩ ∧ Bounds ⟨884874,13586423,12,602⟩ := by
  refine useSegment (k := 8192) piece829 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece831 : Valid 13602823 ⟨885872,13602811,32,569⟩ ∧ Bounds ⟨885872,13602811,32,569⟩ := by
  refine useSegment (k := 8192) piece830 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece832 : Valid 13619207 ⟨886907,13619191,2,568⟩ ∧ Bounds ⟨886907,13619191,2,568⟩ := by
  refine useSegment (k := 8192) piece831 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece833 : Valid 13635591 ⟨887895,13635571,8,582⟩ ∧ Bounds ⟨887895,13635571,8,582⟩ := by
  refine useSegment (k := 8192) piece832 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece834 : Valid 13651975 ⟨888887,13651973,30,580⟩ ∧ Bounds ⟨888887,13651973,30,580⟩ := by
  refine useSegment (k := 8192) piece833 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece835 : Valid 13668359 ⟨889910,13668349,8,588⟩ ∧ Bounds ⟨889910,13668349,8,588⟩ := by
  refine useSegment (k := 8192) piece834 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece836 : Valid 13684743 ⟨890911,13684739,22,576⟩ ∧ Bounds ⟨890911,13684739,22,576⟩ := by
  refine useSegment (k := 8192) piece835 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece837 : Valid 13701127 ⟨891902,13701119,6,582⟩ ∧ Bounds ⟨891902,13701119,6,582⟩ := by
  refine useSegment (k := 8192) piece836 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece838 : Valid 13717511 ⟨892911,13717489,18,605⟩ ∧ Bounds ⟨892911,13717489,18,605⟩ := by
  refine useSegment (k := 8192) piece837 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece839 : Valid 13733895 ⟨893902,13733873,40,611⟩ ∧ Bounds ⟨893902,13733873,40,611⟩ := by
  refine useSegment (k := 8192) piece838 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece840 : Valid 13750279 ⟨894892,13750259,58,639⟩ ∧ Bounds ⟨894892,13750259,58,639⟩ := by
  refine useSegment (k := 8192) piece839 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece841 : Valid 13766663 ⟨895883,13766657,64,633⟩ ∧ Bounds ⟨895883,13766657,64,633⟩ := by
  refine useSegment (k := 8192) piece840 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece842 : Valid 13783047 ⟨896882,13783027,8,613⟩ ∧ Bounds ⟨896882,13783027,8,613⟩ := by
  refine useSegment (k := 8192) piece841 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece843 : Valid 13799431 ⟨897907,13799399,48,637⟩ ∧ Bounds ⟨897907,13799399,48,637⟩ := by
  refine useSegment (k := 8192) piece842 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece844 : Valid 13815815 ⟨898895,13815779,6,638⟩ ∧ Bounds ⟨898895,13815779,6,638⟩ := by
  refine useSegment (k := 8192) piece843 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece845 : Valid 13832199 ⟨899891,13832173,6,657⟩ ∧ Bounds ⟨899891,13832173,6,657⟩ := by
  refine useSegment (k := 8192) piece844 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece846 : Valid 13848583 ⟨900902,13848581,34,652⟩ ∧ Bounds ⟨900902,13848581,34,652⟩ := by
  refine useSegment (k := 8192) piece845 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece847 : Valid 13864967 ⟨901895,13864919,28,644⟩ ∧ Bounds ⟨901895,13864919,28,644⟩ := by
  refine useSegment (k := 8192) piece846 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece848 : Valid 13881351 ⟨902897,13881337,6,650⟩ ∧ Bounds ⟨902897,13881337,6,650⟩ := by
  refine useSegment (k := 8192) piece847 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece849 : Valid 13897735 ⟨903914,13897717,6,649⟩ ∧ Bounds ⟨903914,13897717,6,649⟩ := by
  refine useSegment (k := 8192) piece848 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece850 : Valid 13914119 ⟨904921,13914107,6,636⟩ ∧ Bounds ⟨904921,13914107,6,636⟩ := by
  refine useSegment (k := 8192) piece849 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece851 : Valid 13930503 ⟨905918,13930481,22,653⟩ ∧ Bounds ⟨905918,13930481,22,653⟩ := by
  refine useSegment (k := 8192) piece850 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece852 : Valid 13946887 ⟨906900,13946879,40,659⟩ ∧ Bounds ⟨906900,13946879,40,659⟩ := by
  refine useSegment (k := 8192) piece851 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece853 : Valid 13963271 ⟨907877,13963267,8,643⟩ ∧ Bounds ⟨907877,13963267,8,643⟩ := by
  refine useSegment (k := 8192) piece852 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece854 : Valid 13979655 ⟨908853,13979639,10,643⟩ ∧ Bounds ⟨908853,13979639,10,643⟩ := by
  refine useSegment (k := 8192) piece853 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece855 : Valid 13996039 ⟨909826,13996019,22,649⟩ ∧ Bounds ⟨909826,13996019,22,649⟩ := by
  refine useSegment (k := 8192) piece854 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece856 : Valid 14012423 ⟨910827,14012417,24,650⟩ ∧ Bounds ⟨910827,14012417,24,650⟩ := by
  refine useSegment (k := 8192) piece855 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece857 : Valid 14028807 ⟨911828,14028761,22,622⟩ ∧ Bounds ⟨911828,14028761,22,622⟩ := by
  refine useSegment (k := 8192) piece856 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece858 : Valid 14045191 ⟨912818,14045167,14,592⟩ ∧ Bounds ⟨912818,14045167,14,592⟩ := by
  refine useSegment (k := 8192) piece857 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece859 : Valid 14061575 ⟨913803,14061557,10,566⟩ ∧ Bounds ⟨913803,14061557,10,566⟩ := by
  refine useSegment (k := 8192) piece858 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece860 : Valid 14077959 ⟨914797,14077949,22,579⟩ ∧ Bounds ⟨914797,14077949,22,579⟩ := by
  refine useSegment (k := 8192) piece859 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece861 : Valid 14094343 ⟨915806,14094341,18,602⟩ ∧ Bounds ⟨915806,14094341,18,602⟩ := by
  refine useSegment (k := 8192) piece860 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece862 : Valid 14110727 ⟨916816,14110721,4,549⟩ ∧ Bounds ⟨916816,14110721,4,549⟩ := by
  refine useSegment (k := 8192) piece861 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece863 : Valid 14127111 ⟨917804,14127101,48,555⟩ ∧ Bounds ⟨917804,14127101,48,555⟩ := by
  refine useSegment (k := 8192) piece862 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece864 : Valid 14143495 ⟨918821,14143487,10,536⟩ ∧ Bounds ⟨918821,14143487,10,536⟩ := by
  refine useSegment (k := 8192) piece863 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece865 : Valid 14159879 ⟨919799,14159867,24,526⟩ ∧ Bounds ⟨919799,14159867,24,526⟩ := by
  refine useSegment (k := 8192) piece864 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece866 : Valid 14176263 ⟨920781,14176247,4,535⟩ ∧ Bounds ⟨920781,14176247,4,535⟩ := by
  refine useSegment (k := 8192) piece865 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece867 : Valid 14192647 ⟨921743,14192617,6,509⟩ ∧ Bounds ⟨921743,14192617,6,509⟩ := by
  refine useSegment (k := 8192) piece866 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece868 : Valid 14209031 ⟨922741,14208989,16,525⟩ ∧ Bounds ⟨922741,14208989,16,525⟩ := by
  refine useSegment (k := 8192) piece867 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece869 : Valid 14225415 ⟨923738,14225377,6,533⟩ ∧ Bounds ⟨923738,14225377,6,533⟩ := by
  refine useSegment (k := 8192) piece868 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece870 : Valid 14241799 ⟨924735,14241797,4,526⟩ ∧ Bounds ⟨924735,14241797,4,526⟩ := by
  refine useSegment (k := 8192) piece869 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece871 : Valid 14258183 ⟨925742,14258177,16,526⟩ ∧ Bounds ⟨925742,14258177,16,526⟩ := by
  refine useSegment (k := 8192) piece870 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece872 : Valid 14274567 ⟨926733,14274553,12,536⟩ ∧ Bounds ⟨926733,14274553,12,536⟩ := by
  refine useSegment (k := 8192) piece871 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece873 : Valid 14290951 ⟨927757,14290943,52,552⟩ ∧ Bounds ⟨927757,14290943,52,552⟩ := by
  refine useSegment (k := 8192) piece872 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece874 : Valid 14307335 ⟨928729,14307331,2,541⟩ ∧ Bounds ⟨928729,14307331,2,541⟩ := by
  refine useSegment (k := 8192) piece873 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece875 : Valid 14323719 ⟨929735,14323717,6,526⟩ ∧ Bounds ⟨929735,14323717,6,526⟩ := by
  refine useSegment (k := 8192) piece874 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece876 : Valid 14340103 ⟨930735,14340101,4,541⟩ ∧ Bounds ⟨930735,14340101,4,541⟩ := by
  refine useSegment (k := 8192) piece875 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece877 : Valid 14356487 ⟨931768,14356471,20,540⟩ ∧ Bounds ⟨931768,14356471,20,540⟩ := by
  refine useSegment (k := 8192) piece876 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece878 : Valid 14372871 ⟨932755,14372863,6,567⟩ ∧ Bounds ⟨932755,14372863,6,567⟩ := by
  refine useSegment (k := 8192) piece877 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece879 : Valid 14389255 ⟨933781,14389231,14,575⟩ ∧ Bounds ⟨933781,14389231,14,575⟩ := by
  refine useSegment (k := 8192) piece878 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece880 : Valid 14405639 ⟨934771,14405627,4,590⟩ ∧ Bounds ⟨934771,14405627,4,590⟩ := by
  refine useSegment (k := 8192) piece879 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece881 : Valid 14422023 ⟨935753,14422021,38,557⟩ ∧ Bounds ⟨935753,14422021,38,557⟩ := by
  refine useSegment (k := 8192) piece880 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece882 : Valid 14438407 ⟨936734,14438401,8,543⟩ ∧ Bounds ⟨936734,14438401,8,543⟩ := by
  refine useSegment (k := 8192) piece881 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece883 : Valid 14454791 ⟨937736,14454779,12,521⟩ ∧ Bounds ⟨937736,14454779,12,521⟩ := by
  refine useSegment (k := 8192) piece882 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece884 : Valid 14471175 ⟨938722,14471147,4,479⟩ ∧ Bounds ⟨938722,14471147,4,479⟩ := by
  refine useSegment (k := 8192) piece883 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece885 : Valid 14487559 ⟨939726,14487523,20,498⟩ ∧ Bounds ⟨939726,14487523,20,498⟩ := by
  refine useSegment (k := 8192) piece884 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece886 : Valid 14503943 ⟨940701,14503921,8,506⟩ ∧ Bounds ⟨940701,14503921,8,506⟩ := by
  refine useSegment (k := 8192) piece885 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece887 : Valid 14520327 ⟨941677,14520323,24,489⟩ ∧ Bounds ⟨941677,14520323,24,489⟩ := by
  refine useSegment (k := 8192) piece886 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece888 : Valid 14536711 ⟨942672,14536693,14,471⟩ ∧ Bounds ⟨942672,14536693,14,471⟩ := by
  refine useSegment (k := 8192) piece887 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece889 : Valid 14553095 ⟨943676,14553079,12,496⟩ ∧ Bounds ⟨943676,14553079,12,496⟩ := by
  refine useSegment (k := 8192) piece888 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece890 : Valid 14569479 ⟨944664,14569469,6,498⟩ ∧ Bounds ⟨944664,14569469,6,498⟩ := by
  refine useSegment (k := 8192) piece889 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece891 : Valid 14585863 ⟨945677,14585843,16,507⟩ ∧ Bounds ⟨945677,14585843,16,507⟩ := by
  refine useSegment (k := 8192) piece890 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece892 : Valid 14602247 ⟨946676,14602243,20,517⟩ ∧ Bounds ⟨946676,14602243,20,517⟩ := by
  refine useSegment (k := 8192) piece891 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece893 : Valid 14618631 ⟨947658,14618629,2,523⟩ ∧ Bounds ⟨947658,14618629,2,523⟩ := by
  refine useSegment (k := 8192) piece892 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece894 : Valid 14635015 ⟨948622,14635013,40,547⟩ ∧ Bounds ⟨948622,14635013,40,547⟩ := by
  refine useSegment (k := 8192) piece893 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece895 : Valid 14651399 ⟨949598,14651393,4,559⟩ ∧ Bounds ⟨949598,14651393,4,559⟩ := by
  refine useSegment (k := 8192) piece894 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece896 : Valid 14667783 ⟨950610,14667733,30,525⟩ ∧ Bounds ⟨950610,14667733,30,525⟩ := by
  refine useSegment (k := 8192) piece895 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece897 : Valid 14684167 ⟨951627,14684161,14,515⟩ ∧ Bounds ⟨951627,14684161,14,515⟩ := by
  refine useSegment (k := 8192) piece896 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece898 : Valid 14700551 ⟨952588,14700533,6,497⟩ ∧ Bounds ⟨952588,14700533,6,497⟩ := by
  refine useSegment (k := 8192) piece897 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece899 : Valid 14716935 ⟨953586,14716931,4,492⟩ ∧ Bounds ⟨953586,14716931,4,492⟩ := by
  refine useSegment (k := 8192) piece898 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece900 : Valid 14733319 ⟨954592,14733307,14,491⟩ ∧ Bounds ⟨954592,14733307,14,491⟩ := by
  refine useSegment (k := 8192) piece899 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece901 : Valid 14749703 ⟨955579,14749697,10,478⟩ ∧ Bounds ⟨955579,14749697,10,478⟩ := by
  refine useSegment (k := 8192) piece900 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece902 : Valid 14766087 ⟨956580,14766077,10,489⟩ ∧ Bounds ⟨956580,14766077,10,489⟩ := by
  refine useSegment (k := 8192) piece901 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece903 : Valid 14782471 ⟨957604,14782429,20,474⟩ ∧ Bounds ⟨957604,14782429,20,474⟩ := by
  refine useSegment (k := 8192) piece902 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece904 : Valid 14798855 ⟨958583,14798851,42,452⟩ ∧ Bounds ⟨958583,14798851,42,452⟩ := by
  refine useSegment (k := 8192) piece903 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece905 : Valid 14815239 ⟨959579,14815223,34,471⟩ ∧ Bounds ⟨959579,14815223,34,471⟩ := by
  refine useSegment (k := 8192) piece904 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece906 : Valid 14831623 ⟨960570,14831617,6,485⟩ ∧ Bounds ⟨960570,14831617,6,485⟩ := by
  refine useSegment (k := 8192) piece905 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece907 : Valid 14848007 ⟨961581,14847967,60,496⟩ ∧ Bounds ⟨961581,14847967,60,496⟩ := by
  refine useSegment (k := 8192) piece906 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece908 : Valid 14864391 ⟨962565,14864383,26,457⟩ ∧ Bounds ⟨962565,14864383,26,457⟩ := by
  refine useSegment (k := 8192) piece907 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece909 : Valid 14880775 ⟨963540,14880769,30,418⟩ ∧ Bounds ⟨963540,14880769,30,418⟩ := by
  refine useSegment (k := 8192) piece908 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece910 : Valid 14897159 ⟨964524,14897147,16,396⟩ ∧ Bounds ⟨964524,14897147,16,396⟩ := by
  refine useSegment (k := 8192) piece909 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece911 : Valid 14913543 ⟨965495,14913533,4,357⟩ ∧ Bounds ⟨965495,14913533,4,357⟩ := by
  refine useSegment (k := 8192) piece910 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece912 : Valid 14929927 ⟨966479,14929919,6,340⟩ ∧ Bounds ⟨966479,14929919,6,340⟩ := by
  refine useSegment (k := 8192) piece911 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece913 : Valid 14946311 ⟨967483,14946299,22,349⟩ ∧ Bounds ⟨967483,14946299,22,349⟩ := by
  refine useSegment (k := 8192) piece912 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece914 : Valid 14962695 ⟨968456,14962693,6,374⟩ ∧ Bounds ⟨968456,14962693,6,374⟩ := by
  refine useSegment (k := 8192) piece913 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece915 : Valid 14979079 ⟨969433,14979077,6,373⟩ ∧ Bounds ⟨969433,14979077,6,373⟩ := by
  refine useSegment (k := 8192) piece914 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece916 : Valid 14995463 ⟨970439,14995451,22,366⟩ ∧ Bounds ⟨970439,14995451,22,366⟩ := by
  refine useSegment (k := 8192) piece915 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece917 : Valid 15011847 ⟨971421,15011839,12,364⟩ ∧ Bounds ⟨971421,15011839,12,364⟩ := by
  refine useSegment (k := 8192) piece916 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece918 : Valid 15028231 ⟨972422,15028219,2,342⟩ ∧ Bounds ⟨972422,15028219,2,342⟩ := by
  refine useSegment (k := 8192) piece917 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece919 : Valid 15044615 ⟨973414,15044593,20,339⟩ ∧ Bounds ⟨973414,15044593,20,339⟩ := by
  refine useSegment (k := 8192) piece918 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece920 : Valid 15060999 ⟨974407,15060973,6,315⟩ ∧ Bounds ⟨974407,15060973,6,315⟩ := by
  refine useSegment (k := 8192) piece919 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece921 : Valid 15077383 ⟨975396,15077371,2,317⟩ ∧ Bounds ⟨975396,15077371,2,317⟩ := by
  refine useSegment (k := 8192) piece920 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece922 : Valid 15093767 ⟨976374,15093751,14,290⟩ ∧ Bounds ⟨976374,15093751,14,290⟩ := by
  refine useSegment (k := 8192) piece921 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece923 : Valid 15110151 ⟨977359,15110143,14,312⟩ ∧ Bounds ⟨977359,15110143,14,312⟩ := by
  refine useSegment (k := 8192) piece922 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece924 : Valid 15126535 ⟨978345,15126509,18,298⟩ ∧ Bounds ⟨978345,15126509,18,298⟩ := by
  refine useSegment (k := 8192) piece923 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece925 : Valid 15142919 ⟨979329,15142909,18,291⟩ ∧ Bounds ⟨979329,15142909,18,291⟩ := by
  refine useSegment (k := 8192) piece924 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece926 : Valid 15159303 ⟨980320,15159269,10,262⟩ ∧ Bounds ⟨980320,15159269,10,262⟩ := by
  refine useSegment (k := 8192) piece925 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece927 : Valid 15175687 ⟨981339,15175673,4,223⟩ ∧ Bounds ⟨981339,15175673,4,223⟩ := by
  refine useSegment (k := 8192) piece926 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece928 : Valid 15192071 ⟨982305,15192019,6,222⟩ ∧ Bounds ⟨982305,15192019,6,222⟩ := by
  refine useSegment (k := 8192) piece927 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece929 : Valid 15208455 ⟨983286,15208423,24,231⟩ ∧ Bounds ⟨983286,15208423,24,231⟩ := by
  refine useSegment (k := 8192) piece928 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece930 : Valid 15224839 ⟨984267,15224837,18,268⟩ ∧ Bounds ⟨984267,15224837,18,268⟩ := by
  refine useSegment (k := 8192) piece929 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece931 : Valid 15241223 ⟨985270,15241201,2,264⟩ ∧ Bounds ⟨985270,15241201,2,264⟩ := by
  refine useSegment (k := 8192) piece930 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece932 : Valid 15257607 ⟨986277,15257603,12,252⟩ ∧ Bounds ⟨986277,15257603,12,252⟩ := by
  refine useSegment (k := 8192) piece931 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece933 : Valid 15273991 ⟨987283,15273971,10,228⟩ ∧ Bounds ⟨987283,15273971,10,228⟩ := by
  refine useSegment (k := 8192) piece932 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece934 : Valid 15290375 ⟨988276,15290357,28,264⟩ ∧ Bounds ⟨988276,15290357,28,264⟩ := by
  refine useSegment (k := 8192) piece933 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece935 : Valid 15306759 ⟨989259,15306757,36,286⟩ ∧ Bounds ⟨989259,15306757,36,286⟩ := by
  refine useSegment (k := 8192) piece934 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece936 : Valid 15323143 ⟨990254,15323123,64,307⟩ ∧ Bounds ⟨990254,15323123,64,307⟩ := by
  refine useSegment (k := 8192) piece935 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece937 : Valid 15339527 ⟨991229,15339503,30,310⟩ ∧ Bounds ⟨991229,15339503,30,310⟩ := by
  refine useSegment (k := 8192) piece936 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece938 : Valid 15355911 ⟨992236,15355897,14,321⟩ ∧ Bounds ⟨992236,15355897,14,321⟩ := by
  refine useSegment (k := 8192) piece937 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece939 : Valid 15372295 ⟨993206,15372293,4,320⟩ ∧ Bounds ⟨993206,15372293,4,320⟩ := by
  refine useSegment (k := 8192) piece938 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece940 : Valid 15388679 ⟨994179,15388657,8,332⟩ ∧ Bounds ⟨994179,15388657,8,332⟩ := by
  refine useSegment (k := 8192) piece939 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece941 : Valid 15405063 ⟨995140,15405041,4,363⟩ ∧ Bounds ⟨995140,15405041,4,363⟩ := by
  refine useSegment (k := 8192) piece940 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece942 : Valid 15421447 ⟨996138,15421423,12,393⟩ ∧ Bounds ⟨996138,15421423,12,393⟩ := by
  refine useSegment (k := 8192) piece941 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece943 : Valid 15437831 ⟨997103,15437827,14,379⟩ ∧ Bounds ⟨997103,15437827,14,379⟩ := by
  refine useSegment (k := 8192) piece942 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece944 : Valid 15454215 ⟨998089,15454199,10,371⟩ ∧ Bounds ⟨998089,15454199,10,371⟩ := by
  refine useSegment (k := 8192) piece943 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
private theorem piece945 : Valid 15470599 ⟨999072,15470597,4,343⟩ ∧ Bounds ⟨999072,15470597,4,343⟩ := by
  refine useSegment (k := 8192) piece944 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 10000000 in
theorem piece946 : Valid 15485869 ⟨1000000,15485867,4,343⟩ ∧ Bounds ⟨1000000,15485867,4,343⟩ := by
  refine useSegment (k := 7635) piece945 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

end PrimeGapMillion

open PrimeGapMillion in
theorem OMA.solution : OMA.R_OeisA92243_conjecture4_R1.H1 := by
  intro M hM
  refine ⟨1000000,by omega,by decide,?_⟩
  have h := piece946.1.2.2.2.2
  change OeisA92243.a 1000000 = 343 at h
  omega
