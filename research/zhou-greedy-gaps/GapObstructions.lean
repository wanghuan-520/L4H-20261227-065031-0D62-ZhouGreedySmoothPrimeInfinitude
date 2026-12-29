import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.Positivity
import Target

namespace Zhou

/-- The elementary factorial interval immediately above `N! + 1` contains no primes. -/
theorem factorial_interval_composite {N q : ℕ}
    (hlo : N.factorial + 2 ≤ q) (hhi : q ≤ N.factorial + N) : ¬q.Prime := by
  intro hprime
  let k := q - N.factorial
  have hq : N.factorial + k = q := by dsimp [k]; omega
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hkN : k ≤ N := by dsimp [k]; omega
  have hd : k ∣ q := by
    rw [← hq]
    exact dvd_add (Nat.dvd_factorial (by omega) hkN) dvd_rfl
  have he := (hprime.dvd_iff_eq (by omega : k ≠ 1)).mp hd
  have hf := Nat.factorial_pos N
  omega

/-- No infinite Zhou chain can have bounded jumps, even after deleting a finite prefix. -/
theorem chain_arbitrarily_late_large_gaps {a : ℕ → ℕ} (ha0 : a 0 = 2)
    (ha : ∀ n, zhouSmoothNext (a n) (a (n+1))) (B start : ℕ) :
    ∃ n ≥ start, a n + B < a (n+1) := by
  have hinc (n : ℕ) : a n < a (n+1) := by
    obtain ⟨i, j, he⟩ := (ha n).2.1
    rw [he]
    have hpos : 0 < (2:ℕ)^i * 3^j := by positivity
    omega
  have hbound (n : ℕ) : n ≤ a n := by
    induction n with
    | zero => omega
    | succ n ih => have := hinc n; omega
  let N := max (B+1) (a start)
  let F := N.factorial + 1
  have hstart : a start ≤ F := by
    have hle : a start ≤ N := le_max_right _ _
    have hn := Nat.self_le_factorial N
    dsimp [F]
    omega
  have hex : ∃ k : ℕ, F < a (start + k) := by
    refine ⟨F+1, ?_⟩
    have := hbound (start + (F+1))
    omega
  let k := Nat.find hex
  have hcross : F < a (start+k) := Nat.find_spec hex
  have hk : 0 < k := by
    by_contra hn
    have hzero : k = 0 := by omega
    rw [hzero, Nat.add_zero] at hcross
    omega
  let n := start + (k-1)
  have hn : n+1 = start+k := by dsimp [n]; omega
  have hbefore : a n ≤ F := by
    by_contra h
    exact Nat.find_min hex (show k-1 < k by omega) (by simpa only [n, not_le] using h)
  have hlarge : N.factorial + N < a (n+1) := by
    by_contra h
    rw [← hn] at hcross
    have hprime := (ha n).1
    exact factorial_interval_composite (N := N) (by dsimp [F] at hcross; omega)
      (by omega) hprime
  have hNB : B+1 ≤ N := le_max_left _ _
  refine ⟨n, by dsimp [n]; omega, ?_⟩
  dsimp [F] at hbefore
  omega

/-- Extend any invertible residue class to one in which the next `B` numbers after
sufficiently large representatives are all composite. -/
private theorem composite_progression {m a : ℕ} (hm : 0 < m) (ha : a.Coprime m) (B : ℕ) :
    ∃ M A : ℕ, 0 < M ∧ A.Coprime M ∧ m ∣ M ∧ A ≡ a [MOD m] ∧
      ∀ p, M < p → p ≡ A [MOD M] → ∀ s, 0 < s → s ≤ B → ¬(p+s).Prime := by
  induction B with
  | zero =>
      refine ⟨m,a,hm,ha,dvd_rfl,Nat.ModEq.refl _, ?_⟩
      intro p hp hp' s hs hB
      omega
  | succ B ih =>
      obtain ⟨M,A,hM,hA,hmM,hAa,hblock⟩ := ih
      obtain ⟨r,hrbig,hr⟩ := Nat.exists_infinite_primes (max M (B+1)+1)
      have hrM : M < r := by omega
      have hrB : B+1 < r := by omega
      have hc : M.Coprime r := (Nat.coprime_of_lt_prime hM.ne' hrM hr).symm
      let v := Nat.chineseRemainder hc A (r-(B+1))
      have hvM : (v:ℕ).Coprime M := by
        change Nat.gcd (v:ℕ) M = 1
        rw [v.property.1.gcd_eq]
        exact hA
      have hvr : (v:ℕ).Coprime r := by
        change Nat.gcd (v:ℕ) r = 1
        rw [v.property.2.gcd_eq]
        exact (Nat.coprime_of_lt_prime (by omega) (by omega) hr).symm
      have hdM : M ∣ M*r := ⟨r,rfl⟩
      have hdr : r ∣ M*r := ⟨M,Nat.mul_comm M r⟩
      refine ⟨M*r, v, Nat.mul_pos hM hr.pos, Nat.coprime_mul_iff_right.mpr ⟨hvM,hvr⟩,
        hmM.trans hdM, (v.property.1.of_dvd hmM).trans hAa, ?_⟩
      intro p hp hpv s hs hB
      by_cases hsmall : s ≤ B
      · exact hblock p ((Nat.le_of_dvd (Nat.mul_pos hM hr.pos) hdM).trans_lt hp)
          ((hpv.of_dvd hdM).trans v.property.1) s hs hsmall
      · have he : s = B+1 := by omega
        subst s
        intro hprime
        have hsum := ((hpv.of_dvd hdr).trans v.property.2).add_right (B+1)
        rw [Nat.sub_add_cancel hrB.le] at hsum
        have hd : r ∣ p+(B+1) := Nat.modEq_zero_iff_dvd.mp
          (hsum.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
        have hsize : r < p := (Nat.le_of_dvd (Nat.mul_pos hM hr.pos) hdr).trans_lt hp
        have := (hprime.dvd_iff_eq hr.ne_one).mp hd
        omega

/-- Any reduced class contains arbitrarily large primes followed by at least `B` composites. -/
theorem prime_free_tail_in_residue_class {m a : ℕ} (hm : 0 < m) (ha : a.Coprime m)
    (B T : ℕ) : ∃ p > T, p.Prime ∧ p ≡ a [MOD m] ∧
      ∀ s, 0 < s → s ≤ B → ¬(p+s).Prime := by
  obtain ⟨M,A,hM,hA,hmM,hAa,hblock⟩ := composite_progression hm ha B
  obtain ⟨p,hp,hprime,hpv⟩ := Nat.forall_exists_prime_gt_and_modEq (max M T) hM.ne' hA
  exact ⟨p, (le_max_right _ _).trans_lt hp, hprime,
    (hpv.of_dvd hmM).trans hAa, hblock p ((le_max_left _ _).trans_lt hp) hpv⟩

/-- No fixed gap cutoff suffices on all primes in any reduced residue class. -/
theorem no_uniform_smooth_gap_bound {m a : ℕ} (hm : 0 < m) (ha : a.Coprime m)
    (B T : ℕ) : ∃ p > T, p.Prime ∧ p ≡ a [MOD m] ∧
      ∀ q, zhouSmoothNext p q → p + B < q := by
  obtain ⟨p,hp,hprime,hres,hblock⟩ := prime_free_tail_in_residue_class hm ha B T
  refine ⟨p,hp,hprime,hres,?_⟩
  intro q hnext
  obtain ⟨i,j,he⟩ := hnext.2.1
  by_contra h
  have hs : 0 < (2:ℕ)^i * 3^j := by positivity
  have hle : (2:ℕ)^i * 3^j ≤ B := by omega
  exact hblock _ hs hle (he ▸ hnext.1)

#print axioms chain_arbitrarily_late_large_gaps
#print axioms prime_free_tail_in_residue_class
#print axioms no_uniform_smooth_gap_bound

end Zhou
