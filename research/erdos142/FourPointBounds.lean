import MixedGapCounterexample
import FourPointExtension

/-!
# Four-point bounds for the Erdős extremal function and mixed colour thresholds

The two imported files are adjacent to this one in the research directory.
The bridge translates a finite set so that the old rightmost possible position
is zero. Its signed progression predicate lists the members in reverse order.
-/

namespace KoaOkano.FourPointBounds

open KoaOkano.MixedVanDerWaerden KoaOkano.FourPointExtension

private def translate (N : ℕ) (S : Finset ℕ) : Set ℤ :=
  {z | ∃ x ∈ S, z=(x : ℤ)-N}

private theorem translate_free {N m : ℕ} (hm : 0 < m) (S : Finset ℕ) :
    Free m (translate N S) ↔ ¬ HasAP m S := by
  classical
  constructor
  · rintro free ⟨a,d,hd,terms⟩
    apply free
    refine ⟨(a:ℤ)+((m-1 : ℕ):ℤ)*(d:ℤ)-N, d, by exact_mod_cast hd, ?_⟩
    intro j hj
    let i := m-1-j
    have hi : i < m := by dsimp [i]; omega
    have ij : (i:ℤ)+(j:ℤ)=((m-1 : ℕ):ℤ) := by dsimp [i]; omega
    refine ⟨a+i*d, terms i hi, ?_⟩
    push_cast
    rw [← ij]
    ring
  · intro no
    rintro ⟨z,d,hd,line⟩
    obtain ⟨a, _, ha⟩ := line (m-1) (by omega)
    have hdcast : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd.le
    apply no
    refine ⟨a, d.toNat, by omega, ?_⟩
    intro i hi
    let j := m-1-i
    have hj : j < m := by dsimp [j]; omega
    have ij : (i:ℤ)+(j:ℤ)=((m-1 : ℕ):ℤ) := by dsimp [j]; omega
    obtain ⟨x,hx,hxe⟩ := line j hj
    have eq : (x:ℤ) = (a:ℤ)+(i:ℤ)*d := by
      rw [← ij] at ha
      linear_combination ha - hxe
    have natEq : x=a+i*d.toNat := by
      exact_mod_cast (show (x:ℤ)=(a:ℤ)+(i:ℤ)*(d.toNat:ℤ) by rwa [hdcast])
    rwa [← natEq]

/-- An unrestricted, all-interval inequality for the official extremal function. -/
theorem extend_four {k : ℕ} (hk : 3 ≤ k)
    (residue : k%6=0 ∨ k%6=1 ∨ k%6=2 ∨ k%6=5) (N : ℕ) :
    Erdos142.r k N + 3 ≤ Erdos142.r (k+1) (N+4) := by
  classical
  obtain ⟨hne,hb⟩ := bounds (N := N) (show 1 < k by omega)
  obtain ⟨S,sub,free,hcard⟩ := Nat.sSup_mem hne hb
  change S.card=Erdos142.r k N at hcard
  have oldbound {x : ℕ} (hx : x ∈ S) : x ≤ N := (Finset.mem_Icc.mp (sub hx)).2
  have freeZ := (translate_free (N := N) (by omega : 0 < k) S).mpr ((free_iff (by omega) S).mp free)
  have nonpos : ∀ z ∈ translate N S, z ≤ 0 := by
    rintro z ⟨x,hx,rfl⟩
    have := oldbound hx
    omega
  obtain ⟨h,h1,h4,hgood⟩ := one_hole_four hk residue nonpos freeZ
  let B := (Finset.Icc (N+1) (N+4)).erase (N+h.toNat)
  have hpos : 1 ≤ h.toNat := by omega
  have hle : h.toNat ≤ 4 := by omega
  have hc : B.card=3 := by
    have hit : N+h.toNat ∈ Finset.Icc (N+1) (N+4) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [show B=(Finset.Icc (N+1) (N+4)).erase (N+h.toNat) by rfl,
        Finset.card_erase_of_mem hit, Nat.card_Icc]
    omega
  have dj : Disjoint S B := by
    refine Finset.disjoint_left.mpr ?_
    intro x hs hb'
    have bounds' := Finset.mem_Icc.mp (Finset.mem_erase.mp hb').2
    have := oldbound hs
    omega
  let T := S ∪ B
  have hcardT : T.card = S.card + 3 := by rw [show T=S∪B by rfl, Finset.card_union_of_disjoint dj, hc]
  have subT : T ⊆ Finset.Icc 1 (N+4) := by
    intro x hx
    rcases Finset.mem_union.mp hx with old | last
    · exact Finset.Icc_subset_Icc_right (by omega) (sub old)
    · have hu := Finset.mem_Icc.mp (Finset.mem_erase.mp last).2
      exact Finset.mem_Icc.mpr ⟨by omega, hu.2⟩
  have into : translate N T ⊆ extend (translate N S) h := by
    rintro z ⟨x,hx,rfl⟩
    rcases Finset.mem_union.mp hx with old | tail
    · exact Or.inl ⟨x,old,rfl⟩
    · obtain ⟨ne,interval⟩ := Finset.mem_erase.mp tail
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp interval
      exact Or.inr ⟨by omega, by omega, by omega⟩
  have fr : Free (k+1) (translate N T) := by
    rintro ⟨z,d,hd,all⟩
    exact hgood ⟨z,d,hd,fun j hj => into (all j hj)⟩
  have goodT := (free_iff (by omega : 1 < k+1) T).mpr ((translate_free (by omega) T).mp fr)
  rw [← hcard, ← hcardT]
  exact le_csSup (bounds (N := N+4) (by omega : 1 < k+1)).2 ⟨T,subT,goodT,rfl⟩

/-- A lower bound of four for the mixed diagonal difference in these classes. -/
theorem diagonal_gap_four {k c : ℕ} (hk : 3 ≤ k) (hc : 0 < c)
    (residue : k%6=0 ∨ k%6=1 ∨ k%6=2 ∨ k%6=5) :
    w2 k c + 4 ≤ w2 (k+1) (c+1) :=
  diagonal_gap_of_extension (by omega) hc (by decide) (extend_four hk residue)

end KoaOkano.FourPointBounds
