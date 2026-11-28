import MixedGapDensity
import Mathlib.Combinatorics.Additive.Corner.Roth

/-!
# Uniform density bounds in every interval of colours

The finite bounds below do not depend on the location of the interval. In
length three we discharge the density hypothesis using Roth's theorem in
mathlib, including the change of interval from [1,N] to [0,N).
-/

namespace KoaOkano.UniformMixedGaps

open KoaOkano.MixedVanDerWaerden KoaOkano.MixedGapDensity
open Erdos142 (r)
open Filter Topology

private theorem smaller {k : ℕ} {S T : Finset ℕ} (sub : T ⊆ S)
    (free : ¬ HasAP k S) : ¬ HasAP k T := by
  rintro ⟨a,d,hd,line⟩
  exact free ⟨a,d,hd,fun i hi => sub (line i hi)⟩

theorem r_add_le {k : ℕ} (hk : 1 < k) (Y X : ℕ) : r k (Y+X) ≤ r k Y + r k X := by
  classical
  obtain ⟨hne,hb⟩ := bounds (N := Y+X) hk
  obtain ⟨S,sub,free,card⟩ := Nat.sSup_mem hne hb
  change S.card = r k (Y+X) at card
  let A := S.filter (fun x => x ≤ Y)
  let B := S.filter (fun x => ¬ x ≤ Y)
  let T := B.image (fun x => x-Y)
  have fr := (free_iff hk S).mp free
  have left : A.card ≤ r k Y := by
    apply le_csSup (bounds (N := Y) hk).2
    refine ⟨A,?_,(free_iff hk A).mpr (smaller (Finset.filter_subset _ _) fr),rfl⟩
    intro x hx
    obtain ⟨hs,lo⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (sub hs)).1,lo⟩
  have right : B.card ≤ r k X := by
    have inj : (↑B : Set ℕ).InjOn (fun x => x-Y) := by
      intro x hx y hy h
      have h₁ := (Finset.mem_filter.mp hx).2
      have h₂ := (Finset.mem_filter.mp hy).2
      dsimp at h
      omega
    have hc : T.card = B.card := Finset.card_image_of_injOn inj
    rw [← hc]
    apply le_csSup (bounds (N := X) hk).2
    refine ⟨T,?_,(free_iff hk T).mpr ?_,rfl⟩
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hs,large⟩ := Finset.mem_filter.mp hy
      have size := (Finset.mem_Icc.mp (sub hs)).2
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · rintro ⟨a,d,hd,line⟩
      apply fr
      refine ⟨a+Y,d,hd,?_⟩
      intro i hi
      obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp (line i hi)
      obtain ⟨hs,large⟩ := Finset.mem_filter.mp hy
      rwa [show a+Y+i*d=y by omega]
  have sum : A.card+B.card=S.card := Finset.card_filter_add_card_filter_not _
  omega

/-- A colour interval of length X maps to an extremal interval of length at most kX. -/
theorem threshold_add_le {k : ℕ} (hk : 1 < k) (c d : ℕ) :
    w2 k (c+d) ≤ w2 k c + w2 k d := by
  have l := (forces_iff hk).mp ((w2_le_iff (c := c) hk).mp le_rfl)
  have h := (forces_iff hk).mp ((w2_le_iff (c := d) hk).mp le_rfl)
  apply (w2_le_iff hk).mpr
  apply (forces_iff hk).mpr
  have add := r_add_le hk (w2 k c) (w2 k d)
  omega

theorem threshold_mono {k : ℕ} (hk : 1 < k) : Monotone (w2 k) := by
  intro c d cd
  apply (w2_le_iff hk).mpr
  apply (forces_iff hk).mpr
  have h := (forces_iff hk).mp ((w2_le_iff (c := d) hk).mp le_rfl)
  omega

open Classical in
noncomputable def extremaIn (k t Y X : ℕ) : Finset ℕ :=
  (Finset.Icc Y (Y+X)).filter (fun n => r (k+1) n < r k n+t)

open Classical in
noncomputable def coloursIn (k g s Y X : ℕ) : Finset ℕ :=
  (Finset.Ioc Y (Y+X)).filter (fun c => w2 (k+1) (c+s) ≤ w2 k c+g)

theorem interval_extrema {k : ℕ} (hk : 1 < k) (t Y X : ℕ) :
    (extremaIn k t Y X).card ≤ (2*2^t) * (r k X+1) := by
  classical
  let C := 2*2^t
  have cp : 0 < C := by dsimp [C]; positivity
  let P := (Finset.range C).product (Finset.Icc (r k Y) (r k (Y+X)))
  have map : Set.MapsTo (fun n : ℕ => (n%C,r k n)) (extremaIn k t Y X : Set ℕ) P := by
    intro n hn
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ cp),
      Finset.mem_Icc.mpr ⟨r_mono hk lo,r_mono hk hi⟩⟩
  have impossible {n m : ℕ} (hlt : n < m) (hm : m ∈ extremaIn k t Y X)
      (h₁ : n%C=m%C) (h₂ : r k n=r k m) : False := by
    have large := (separated_extension hk t n).trans
      (r_mono (by omega : 1 < k+1) (distance_of_residue hlt h₁))
    have small := (Finset.mem_filter.mp hm).2
    omega
  have inj : (↑(extremaIn k t Y X) : Set ℕ).InjOn (fun n : ℕ => (n%C,r k n)) := by
    intro n hn m hm h
    have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    rcases lt_trichotomy n m with lt | eq | gt
    · exact (impossible lt hm a b).elim
    · exact eq
    · exact (impossible gt hn a.symm b.symm).elim
  have rangeBound : r k (Y+X)+1-r k Y ≤ r k X+1 := by
    have := r_add_le hk Y X
    omega
  calc
    _ ≤ P.card := Finset.card_le_card_of_injOn _ map inj
    _ = C*(r k (Y+X)+1-r k Y) := by simp [P,Nat.card_Icc]
    _ ≤ _ := Nat.mul_le_mul_left C rangeBound

theorem interval_colours {k : ℕ} (hk : 1 < k) (g s Y X : ℕ) :
    (coloursIn k g s Y X).card ≤ (2*2^(g+1)) * (r k (k*X)+1) := by
  classical
  have map : Set.MapsTo (w2 k) (coloursIn k g s Y X : Set ℕ)
      (extremaIn k (g+1) (w2 k Y) (k*X)) := by
    intro c hc
    obtain ⟨hi,small⟩ := Finset.mem_filter.mp hc
    obtain ⟨lo,up⟩ := Finset.mem_Ioc.mp hi
    have lb := threshold_mono hk lo.le
    have ub := (threshold_mono hk up).trans (threshold_add_le hk Y X)
    have width := w2_le_mul hk X
    have eq := threshold_exact hk (by omega : 0 < c)
    have later := (forces_iff (k := k+1) (by omega)).mp ((w2_le_iff (by omega)).mp small)
    have inc := r_mono (by omega : 1 < k+1) (Nat.le_add_right (w2 k c) g)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lb, by omega⟩,by omega⟩
  have inj : (↑(coloursIn k g s Y X) : Set ℕ).InjOn (w2 k) := by
    intro c hc d hd eq
    have cpos := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hc).1).1
    have dpos := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1
    have h := threshold_exact hk (by omega : 0 < c)
    rw [eq] at h
    have := threshold_exact hk (by omega : 0 < d)
    omega
  exact (Finset.card_le_card_of_injOn _ map inj).trans (interval_extrema hk (g+1) (w2 k Y) (k*X))

theorem uniform_extremal_density {k : ℕ} (hk : 1 < k) (t : ℕ) (start : ℕ → ℕ)
    (szemeredi : Tendsto (fun n : ℕ => (r k n : ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => ((extremaIn k t (start X) X).card : ℝ)/X) atTop (𝓝 0) :=
  density_bound (m := 1) (C := 2*2^t) (by decide)
    (fun X => by simpa using interval_extrema hk t (start X) X) szemeredi

theorem uniform_colour_density {k : ℕ} (hk : 1 < k) (g s : ℕ) (start : ℕ → ℕ)
    (szemeredi : Tendsto (fun n : ℕ => (r k n : ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => ((coloursIn k g s (start X) X).card : ℝ)/X) atTop (𝓝 0) :=
  density_bound (by omega : 0 < k) (fun X => interval_colours hk g s (start X) X) szemeredi

private theorem three_equiv (S : Finset ℕ) : ThreeAPFree (S : Set ℕ) ↔ ¬ HasAP 3 S := by
  constructor
  · rintro h ⟨a,d,hd,line⟩
    have l₀ : a ∈ S := by simpa using line 0 (by decide)
    have l₁ : a+d ∈ S := by simpa using line 1 (by decide)
    have l₂ := line 2 (by decide)
    have eq := h l₀ l₁ l₂ (by omega)
    omega
  · intro no a ha b hb c hc e
    by_contra ne
    have triple {x y z : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
        (lt : x < y) (sum : x+z=y+y) : False := by
      apply no
      refine ⟨x,y-x,by omega,?_⟩
      intro i hi
      interval_cases i
      · simpa using hx
      · simpa [show x+(y-x)=y by omega] using hy
      · rwa [show x+2*(y-x)=z by omega]
    by_cases ab : a < b
    · exact triple ha hb hc ab e
    · exact triple hc hb ha (by omega) (by omega)

theorem r_three_eq_roth (N : ℕ) : r 3 N = rothNumberNat N := by
  classical
  let I := Finset.Icc 1 N
  have shift : I=Finset.Ico 1 (N+1) := by
    ext x
    simp [I]
  have bridge : addRothNumber I = rothNumberNat N := by
    rw [shift, addRothNumber_Ico]
    simp
  rw [← bridge]
  apply le_antisymm
  · obtain ⟨hne,hb⟩ := bounds (N := N) (by decide : 1 < 3)
    obtain ⟨S,sub,free,card⟩ := Nat.sSup_mem hne hb
    change S.card=r 3 N at card
    rw [← card]
    exact ((three_equiv S).mpr ((free_iff (by decide) S).mp free)).le_addRothNumber sub
  · obtain ⟨S,sub,card,free⟩ := addRothNumber_spec I
    exact le_csSup (bounds (N := N) (by decide : 1 < 3)).2
      ⟨S,sub,(free_iff (by decide) S).mpr ((three_equiv S).mp free),card⟩

/-- Fully kernel-checked upper Banach density zero for both differences at
k=3, using the existing mathlib proof of Roth's theorem. -/
theorem uniform_three (g s : ℕ) (start : ℕ → ℕ) :
    Tendsto (fun X : ℕ => ((coloursIn 3 g s (start X) X).card : ℝ)/X) atTop (𝓝 0) := by
  apply uniform_colour_density (by decide)
  simpa only [r_three_eq_roth] using rothNumberNat_isLittleO_id.tendsto_div_nhds_zero

end KoaOkano.UniformMixedGaps
