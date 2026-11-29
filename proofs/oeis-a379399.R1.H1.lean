import OMAReductions.R_oeis_a379399_R1

/-! Enumerate the multiplicities of the seven possible positive cubes.
The cardinality bound is the number of unused slots, and the last argument
is the amount still to be partitioned. -/

namespace FourCubePartitions
open Multiset

private def enumerate : List ℕ → ℕ → ℕ → List (Multiset ℕ)
  | [], _, n => if n = 0 then [0] else []
  | a::rest, slots, n =>
    (List.range (slots+1)).flatMap fun i =>
      if i*a ≤ n then
        (enumerate rest (slots-i) (n-i*a)).map fun t => replicate i a + t
      else []

private theorem complete (values : List ℕ) (s : Multiset ℕ) (slots : ℕ)
    (hcard : s.card ≤ slots) (hall : ∀ x ∈ s, x ∈ values) :
    s ∈ enumerate values slots s.sum := by
  induction values generalizing s slots with
  | nil =>
    have hz : s = 0 := Multiset.eq_zero_of_forall_notMem (fun x hx => by simpa using hall x hx)
    simp [hz,enumerate]
  | cons a rest ih =>
    let t := s.filter (fun x => x ≠ a)
    let i := s.count a
    have he : replicate i a + t = s := by
      dsimp [i,t]; rw [← Multiset.filter_eq' s a]
      exact Multiset.filter_add_not _ _
    have hc := congrArg Multiset.card he
    simp only [card_add,card_replicate] at hc
    have hsum : i*a+t.sum = s.sum := calc
      _ = (replicate i a + t).sum := by simp [Multiset.sum_add,Multiset.sum_replicate,nsmul_eq_mul,Nat.mul_comm]
      _ = _ := congrArg Multiset.sum he
    have hr : ∀ x ∈ t, x ∈ rest := by
      intro x hx
      obtain ⟨hxs,hxa⟩ := Multiset.mem_filter.mp hx
      exact (List.mem_cons.mp (hall x hxs)).resolve_left hxa
    have hrec := ih t (slots-i) (by omega) hr
    have hsub : s.sum-i*a = t.sum := by rw [←hsum,Nat.add_sub_cancel_left]
    simp only [enumerate,List.mem_flatMap]
    refine ⟨i,List.mem_range.mpr (by omega),?_⟩
    rw [if_pos (hsum ▸ Nat.le_add_right (i*a) t.sum),hsub]
    exact List.mem_map.mpr ⟨t,hrec,he⟩

private def cubes : List ℕ := [1,8,27,64,125,216,343]
private def candidates := (enumerate cubes 9 455).toFinset

private theorem valid_candidates : ∀ s ∈ candidates,
    s.sum = 455 ∧ s.card ≤ 9 ∧ ∀ x ∈ s, x ∈ cubes := by decide +kernel

private theorem cubes_spec : ∀ x ∈ cubes, 0 < x ∧ ∃ k ∈ List.range 8, x=k^3 := by
  decide +kernel

private theorem to_cubes (p : Nat.Partition 455) {x k : ℕ} (hx : x ∈ p.parts) (hxk : x = k^3) :
    x ∈ cubes := by
  have hb := Nat.Partition.le_of_mem_parts hx
  have hp := p.parts_pos hx
  have hk : k ≤ 7 := by
    by_contra! h
    have ht := Nat.pow_le_pow_left (by omega : 8 ≤ k) 3
    omega
  subst x
  interval_cases k <;> first | decide | omega

end FourCubePartitions

open FourCubePartitions OMA.S_oeis_a379399 in
theorem OMA.solution : OMA.R_oeis_a379399_R1.H1 := by
  change ({p : Nat.Partition 455 | p.parts.card ≤ 9 ∧ ∀ x ∈ p.parts, ∃ k : ℕ, x = k^3} : Set _).ncard = 4
  let S := {p : Nat.Partition 455 | p.parts.card ≤ 9 ∧ ∀ x ∈ p.parts, ∃ k : ℕ, x = k^3}
  change S.ncard = 4
  have heq : Nat.Partition.parts '' S = (candidates : Set (Multiset ℕ)) := by
    ext s
    constructor
    · rintro ⟨p,hp,rfl⟩
      change p.parts ∈ (enumerate cubes 9 455).toFinset
      apply List.mem_toFinset.mpr
      have h := complete cubes p.parts 9 hp.1 (fun x hx => by
        obtain ⟨k,hk⟩ := hp.2 x hx
        exact to_cubes p hx hk)
      simpa only [p.parts_sum] using h
    · intro hs
      obtain ⟨hsum,hcard,hm⟩ := valid_candidates s hs
      let p : Nat.Partition 455 := ⟨s,fun hx => (cubes_spec _ (hm _ hx)).1,hsum⟩
      refine ⟨p, ⟨hcard,?_⟩,rfl⟩
      intro x hx
      obtain ⟨k,_,hk⟩ := (cubes_spec x (hm x hx)).2
      exact ⟨k,hk⟩
  rw [← Set.ncard_image_of_injective S (show Function.Injective (@Nat.Partition.parts 455) from
    fun _ _ h => Nat.Partition.ext h),heq,Set.ncard_coe_finset]
  decide +kernel
