import MixedGapCounterexample
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Density of small gaps in progression-free extremal and mixed van der Waerden numbers

The finite inequalities are unconditional. The two limit statements take the
extremal form of Szemerédi's density theorem as an explicit hypothesis.
-/

namespace KoaOkano.MixedGapDensity

open KoaOkano.MixedVanDerWaerden
open Erdos142 (r)

theorem r_mono {k : ℕ} (hk : 1 < k) : Monotone (r k) := by
  classical
  intro n N hn
  obtain ⟨hne,hb⟩ := bounds (N := n) hk
  obtain ⟨S, sub, free, hc⟩ := Nat.sSup_mem hne hb
  change S.card = r k n at hc
  rw [← hc]
  exact le_csSup (bounds (N := N) hk).2
    ⟨S, sub.trans (Finset.Icc_subset_Icc_right hn), free, rfl⟩

private theorem powers_no_three {a d i j l : ℕ} (hd : 0 < d)
    (x : a = 2^i) (y : a+d = 2^j) (z : a+2*d = 2^l) : False := by
  have mono := pow_right_strictMono₀ (by decide : 1 < (2:ℕ))
  have hlt : (2:ℕ)^j < 2^l := by omega
  have jl : j+1 ≤ l := mono.lt_iff_lt.mp hlt
  have doubled := mono.monotone jl
  change (2:ℕ)^(j+1) ≤ 2^l at doubled
  rw [pow_succ, ← y, ← z] at doubled
  have ha : 0 < (2:ℕ)^i := pow_pos (by decide) _
  omega

/-- A gap followed by t powers of two adds t points when the forbidden length
increases by one. The same interval increment works for every starting N. -/
theorem separated_extension {k : ℕ} (hk : 1 < k) (t N : ℕ) :
    r k N + t ≤ r (k+1) (N + 2*2^t) := by
  classical
  obtain ⟨hne,hb⟩ := bounds (N := N) hk
  obtain ⟨S, sub, free, hc⟩ := Nat.sSup_mem hne hb
  change S.card = r k N at hc
  let R := 2^t
  let B := (Finset.range t).image (fun i : ℕ => N + R + 2^i)
  let T := S ∪ B
  have mono := pow_right_strictMono₀ (by decide : 1 < (2:ℕ))
  have inj : Function.Injective (fun i : ℕ => N + R + 2^i) :=
    fun _ _ h => mono.injective (Nat.add_left_cancel h)
  have cardB : B.card=t := by simp [B, Finset.card_image_of_injective _ inj]
  have old {x : ℕ} (hx : x ∈ S) := (Finset.mem_Icc.mp (sub hx)).2
  have newBounds {x : ℕ} (hx : x ∈ B) : N+R < x ∧ x ≤ N+2*R := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have pos : 0 < (2:ℕ)^i := pow_pos (by decide) _
    have le : 2^i ≤ R := mono.monotone (Finset.mem_range.mp hi).le
    omega
  have disj : Disjoint S B := Finset.disjoint_left.mpr fun _ hx hy =>
    ((Nat.le_add_right N R).trans_lt (newBounds hy).1).not_ge (old hx)
  have cardT : T.card = S.card + t := by rw [show T=S∪B by rfl, Finset.card_union_of_disjoint disj, cardB]
  have subT : T ⊆ Finset.Icc 1 (N+2*R) := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.Icc_subset_Icc_right (by omega) (sub h)
    · obtain ⟨lo,hi⟩ := newBounds h
      exact Finset.mem_Icc.mpr ⟨by omega,hi⟩
  have inside {x : ℕ} (hx : x ∈ T) (small : x ≤ N+R) : x ∈ S := by
    rcases Finset.mem_union.mp hx with h | h
    · exact h
    · exact False.elim ((newBounds h).1.not_ge small)
  have beyond {x : ℕ} (hx : x ∈ T) (large : N < x) : x ∈ B := by
    rcases Finset.mem_union.mp hx with h | h
    · exact False.elim (large.not_ge (old h))
    · exact h
  have freeT : ¬ HasAP (k+1) T := by
    rintro ⟨a,d,hd,terms⟩
    by_cases da : R < d
    · apply (free_iff hk S).mp free
      refine ⟨a,d,hd,fun i hi => inside (terms i (by omega)) ?_⟩
      have next := (Finset.mem_Icc.mp (subT (terms (i+1) (by omega)))).2
      rw [Nat.succ_mul] at next
      omega
    · by_cases start : a ≤ N
      · apply (free_iff hk S).mp free
        have prefixOld : ∀ i < k, a+i*d ∈ S := by
          intro i
          induction i with
          | zero =>
            intro _
            simpa using inside (terms 0 (by omega)) (by simpa using start.trans (Nat.le_add_right N R))
          | succ i ih =>
            intro hi
            have prev := old (ih (by omega))
            apply inside (terms _ (by omega))
            rw [Nat.succ_mul]
            omega
        exact ⟨a,d,hd,prefixOld⟩
      · have hit (i : ℕ) (hi : i < k+1) : a+i*d ∈ B := beyond (terms i hi) (by omega)
        obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (hit 0 (by omega))
        obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (hit 1 (by omega))
        obtain ⟨l,_,hl⟩ := Finset.mem_image.mp (hit 2 (by omega))
        simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at hi hj
        exact powers_no_three (a := 2^i) hd rfl (by omega : 2^i+d=2^j) (by omega : 2^i+2*d=2^l)
  rw [← hc, ← cardT]
  exact le_csSup (bounds (N := N+2*R) (by omega : 1 < k+1)).2
    ⟨T,subT,(free_iff (by omega) T).mpr freeT,rfl⟩

open Classical in
noncomputable def smallExtrema (k t X : ℕ) : Finset ℕ :=
  (Finset.range (X+1)).filter (fun n => r (k+1) n < r k n+t)

/-- Distinct members of the same residue class are at least one period apart. -/
theorem distance_of_residue {a b C : ℕ} (hab : a < b) (same : a%C=b%C) : a+C ≤ b := by
  have ha := Nat.mod_add_div a C
  have hb := Nat.mod_add_div b C
  have hq : a/C < b/C := by
    by_contra! hn
    have := Nat.mul_le_mul_left C hn
    omega
  have mul := Nat.mul_le_mul_left C (show a/C+1 ≤ b/C by omega)
  rw [Nat.mul_succ] at mul
  omega

/-- Each residue class contains at most one exception for each value of r k. -/
theorem card_smallExtrema {k : ℕ} (hk : 1 < k) (t X : ℕ) :
    (smallExtrema k t X).card ≤ (2*2^t) * (r k X+1) := by
  classical
  let C := 2*2^t
  have cp : 0 < C := by dsimp [C]; positivity
  let P := (Finset.range C).product (Finset.range (r k X+1))
  have map : Set.MapsTo (fun n : ℕ => (n%C,r k n)) (smallExtrema k t X : Set ℕ) P := by
    intro n hn
    obtain ⟨le,_⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ cp),
      Finset.mem_range.mpr (Nat.lt_succ_of_le (r_mono hk (Nat.le_of_lt_succ (Finset.mem_range.mp le))))⟩
  have impossible {n m : ℕ} (hlt : n < m) (hm : m ∈ smallExtrema k t X)
      (h₁ : n%C=m%C) (h₂ : r k n=r k m) : False := by
    have large := (separated_extension hk t n).trans
      (r_mono (by omega : 1 < k+1) (distance_of_residue hlt h₁))
    have small := (Finset.mem_filter.mp hm).2
    omega
  have inj : (↑(smallExtrema k t X) : Set ℕ).InjOn (fun n : ℕ => (n%C,r k n)) := by
    intro n hn m hm h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    rcases lt_trichotomy n m with lt | eq | gt
    · exact (impossible lt hm h₁ h₂).elim
    · exact eq
    · exact (impossible gt hn h₁.symm h₂.symm).elim
  simpa [P,C] using Finset.card_le_card_of_injOn _ map inj

theorem threshold_exact {k c : ℕ} (hk : 1 < k) (hc : 0 < c) :
    r k (w2 k c) + c = w2 k c := by
  let w := w2 k c
  have yes : r k w+c ≤ w := (forces_iff hk).mp ((w2_le_iff hk).mp le_rfl)
  have pos : 0 < w := by omega
  have before : ¬ (r k (w-1)+c ≤ w-1) := by
    intro h
    have le : w ≤ w-1 := (w2_le_iff hk).mpr ((forces_iff hk).mpr h)
    omega
  have inc := r_mono hk (Nat.sub_le w 1)
  change r k w+c=w
  omega

open Classical in
noncomputable def smallColours (k g s X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun c => w2 (k+1) (c+s) ≤ w2 k c+g)

/-- A finite exceptional-colour bound, uniform in the additional colour count s. -/
theorem card_smallColours {k : ℕ} (hk : 1 < k) (g s X : ℕ) :
    (smallColours k g s X).card ≤ (2*2^(g+1)) * (r k (k*X)+1) := by
  classical
  have map : Set.MapsTo (w2 k) (smallColours k g s X : Set ℕ) (smallExtrema k (g+1) (k*X)) := by
    intro c hc
    obtain ⟨hi,small⟩ := Finset.mem_filter.mp hc
    obtain ⟨cp,cle⟩ := Finset.mem_Icc.mp hi
    have upper := (w2_le_mul hk c).trans (Nat.mul_le_mul_left k cle)
    have eq := threshold_exact hk cp
    have later := (forces_iff (k := k+1) (by omega)).mp ((w2_le_iff (by omega)).mp small)
    have inc := r_mono (by omega : 1 < k+1) (Nat.le_add_right (w2 k c) g)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega⟩
  have inj : (↑(smallColours k g s X) : Set ℕ).InjOn (w2 k) := by
    intro c hc d hd eq
    have cpos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).1
    have dpos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have h := threshold_exact hk cpos
    rw [eq] at h
    have := threshold_exact hk dpos
    omega
  exact (Finset.card_le_card_of_injOn _ map inj).trans (card_smallExtrema hk (g+1) (k*X))

open Filter Topology

/-- A sublinear counting bound remains sublinear after a fixed dilation. -/
theorem density_bound {a f : ℕ → ℕ} {C m : ℕ} (hm : 0 < m)
    (bound : ∀ X, a X ≤ C*(f (m*X)+1))
    (h : Tendsto (fun n : ℕ => (f n : ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (a X : ℝ)/X) atTop (𝓝 0) := by
  have mult : Tendsto (fun n : ℕ => m*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hm) tendsto_id
  have sub : Tendsto (fun X : ℕ => (f (m*X) : ℝ)/(m*X : ℕ)) atTop (𝓝 0) := h.comp mult
  have scaled : Tendsto (fun X : ℕ => (f (m*X) : ℝ)/X) atTop (𝓝 0) := by
    have lim := sub.const_mul (m : ℝ)
    rw [mul_zero] at lim
    apply lim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
    rw [Nat.cast_mul]
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have hX' : (X : ℝ) ≠ 0 := by exact_mod_cast hX.ne'
    field_simp
  have whole := (scaled.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).const_mul (C : ℝ)
  simp only [add_zero, mul_zero] at whole
  refine squeeze_zero (fun X => by positivity) (fun X => ?_) whole
  have le : (a X : ℝ) ≤ C * ((f (m*X) : ℝ)+1) := by exact_mod_cast bound X
  calc
    (a X : ℝ)/X ≤ (C * ((f (m*X) : ℝ)+1))/X := div_le_div_of_nonneg_right le (by positivity)
    _ = (C : ℝ)*((f (m*X) : ℝ)/X+1/X) := by ring

/-- Szemerédi's extremal density theorem implies that the additively bounded
gap between successive extremal functions has natural density zero. -/
theorem density_extrema {k : ℕ} (hk : 1 < k) (t : ℕ)
    (szemeredi : Tendsto (fun n : ℕ => (r k n : ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => ((smallExtrema k t X).card : ℝ)/X) atTop (𝓝 0) :=
  density_bound (m := 1) (C := 2*2^t) (by decide)
    (fun X => by simpa using card_smallExtrema hk t X) szemeredi

/-- For each fixed length and shift, the colours giving a bounded mixed gap
have natural density zero. The only analytic input is the named hypothesis. -/
theorem density_colours {k : ℕ} (hk : 1 < k) (g s : ℕ)
    (szemeredi : Tendsto (fun n : ℕ => (r k n : ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => ((smallColours k g s X).card : ℝ)/X) atTop (𝓝 0) :=
  density_bound (by omega : 0 < k) (card_smallColours hk g s) szemeredi

end KoaOkano.MixedGapDensity
