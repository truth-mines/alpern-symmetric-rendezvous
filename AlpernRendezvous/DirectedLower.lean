module

public import AlpernRendezvous.GridDomination
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi

/-!
# Directed-Line Finite-Horizon Reduction and Z₂ Cholesky Lower Bound

This file proves the finite-horizon lower-bound reduction (Han–Du–Vera–Zuluaga 2008, Lemma 4)
for Alpern's symmetric rendezvous problem on the directed line, together with its Z₂-symmetric
Cholesky SDP weak-duality certificate bridge, **without assuming existence of an optimal
mixed strategy**:

* `directedRendezvousValue_ge_of_cholesky_blocks`: given integer factor matrices `Lp, Lm`
  certifying the entrywise inequalities `2q (Lp Lpᵀ + Lm Lmᵀ) ≤ B² (q A₄ - 4p (J - I))` and
  `2q (Lp Lpᵀ - Lm Lmᵀ) ≤ B² (q C₄ - 4p J)` (a copositive PSD-plus-nonnegative decomposition)
  with `p / q < n`, proves `ENNReal.ofReal (p / q) ≤ directedRendezvousValue`.
* `symmetricRendezvousValue_ge_of_cholesky_blocks`: immediate corollary for the undirected
  symmetric rendezvous value `R^s` via `directedRendezvousValue_le_symmetricRendezvousValue`.
-/

set_option autoImplicit false

@[expose] public section

open scoped ENNReal NNReal BigOperators
open MeasureTheory

namespace AlpernRendezvous

section PrefixBijection

lemma sum_bool_pow_lt :
    ∀ (m : ℕ) (b : Fin m → Bool),
      (∑ r : Fin m, if b r then 2 ^ r.1 else 0) < 2 ^ m
  | 0, _ => by simp
  | m + 1, b => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_bool_pow_lt m (fun r => b r.castSucc)
    have hlast : (if b (Fin.last m) then 2 ^ (Fin.last m).1 else 0) ≤ 2 ^ m := by
      cases b (Fin.last m) <;> simp
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    simp only [Fin.val_castSucc]
    omega

lemma sum_nat_bits_eq :
    ∀ (m idx : ℕ), idx < 2 ^ m →
      (∑ r : Fin m, if (idx / 2 ^ r.1) % 2 = 1 then 2 ^ r.1 else 0) = idx
  | 0, idx, h => by simp; omega
  | m + 1, idx, h => by
    rw [Fin.sum_univ_succ]
    have hdiv_lt : idx / 2 < 2 ^ m := by
      rw [Nat.pow_succ] at h
      omega
    have ih := sum_nat_bits_eq m (idx / 2) hdiv_lt
    have htail :
        (∑ r : Fin m, if (idx / 2 ^ r.succ.1) % 2 = 1 then 2 ^ r.succ.1 else 0) =
          2 * ∑ r : Fin m, if ((idx / 2) / 2 ^ r.1) % 2 = 1 then 2 ^ r.1 else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hdiv : idx / 2 ^ (r.1 + 1) = (idx / 2) / 2 ^ r.1 := by
        rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
      have hpow : 2 ^ (r.1 + 1) = 2 * 2 ^ r.1 := by rw [Nat.pow_succ']
      simp only [Fin.val_succ]
      rw [hdiv, hpow]
      split_ifs <;> ring
    rw [htail, ih]
    simp only [Fin.val_zero, pow_zero, Nat.div_one]
    have hmod : idx % 2 = 0 ∨ idx % 2 = 1 := Nat.mod_two_eq_zero_or_one idx
    rcases hmod with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

lemma sum_bool_pow_bit :
    ∀ (m : ℕ) (b : Fin m → Bool) (r : Fin m),
      ((∑ j : Fin m, if b j then 2 ^ j.1 else 0) / 2 ^ r.1) % 2 = if b r then 1 else 0
  | 0, _, r => Fin.elim0 r
  | m + 1, b, r => by
    rw [Fin.sum_univ_succ]
    set s := ∑ j : Fin m, if b j.succ then 2 ^ j.1 else 0
    have htail :
        (∑ j : Fin m, if b j.succ then 2 ^ j.succ.1 else 0) = 2 * s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.val_succ, Nat.pow_succ']
      split_ifs <;> ring
    rw [htail]
    simp only [Fin.val_zero, pow_zero]
    refine Fin.cases ?_ ?_ r
    · simp only [Fin.val_zero, pow_zero, Nat.div_one]
      cases b 0 <;> simp
    · intro r'
      simp only [Fin.val_succ, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      have hdiv2 : ((if b 0 then 1 else 0) + 2 * s) / 2 = s := by
        cases b 0
        · simp
        · simp only [↓reduceIte]; omega
      rw [hdiv2]
      exact sum_bool_pow_bit m (fun j => b j.succ) r'

/-- Index in `Fin (2 ^ (n - 1))` corresponding to a length-`n` prefix starting with `+1`. -/
def idxOfPosPrefix (n : ℕ) (g : Fin n → Bool) : Fin (2 ^ (n - 1)) :=
  ⟨∑ r : Fin (n - 1), if g ⟨n - 1 - r.1, by omega⟩ then 2 ^ r.1 else 0,
    sum_bool_pow_lt (n - 1) (fun r => g ⟨n - 1 - r.1, by omega⟩)⟩

/-- Bijection between `Fin (2 ^ (n - 1)) ⊕ Fin (2 ^ (n - 1))` and all length-`n` binary
prefixes `Fin n → Bool`, sending `inl i` to `dirPrefixOfNat n i` and `inr i` to
`dirPrefixNeg n i`. -/
def prefixEquiv (n : ℕ) (hn : 1 ≤ n) :
    Fin (2 ^ (n - 1)) ⊕ Fin (2 ^ (n - 1)) ≃ (Fin n → Bool) where
  toFun
    | Sum.inl i => dirPrefixOfNat n i.1
    | Sum.inr i => dirPrefixNeg n i.1
  invFun g :=
    if g ⟨0, hn⟩ then Sum.inl (idxOfPosPrefix n g)
    else Sum.inr (idxOfPosPrefix n (fun k => !(g k)))
  left_inv x := by
    cases x with
    | inl i =>
      have h0 : dirPrefixOfNat n i.1 ⟨0, hn⟩ = true := by simp [dirPrefixOfNat]
      simp only [h0, ↓reduceIte, Sum.inl.injEq]
      ext
      dsimp [idxOfPosPrefix]
      have hsum_eq :
          (∑ r : Fin (n - 1),
            if dirPrefixOfNat n i.1 ⟨n - 1 - r.1, by omega⟩ then 2 ^ r.1 else 0) =
          ∑ r : Fin (n - 1), if (i.1 / 2 ^ r.1) % 2 = 1 then 2 ^ r.1 else 0 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have hne0 : n - 1 - r.1 ≠ 0 := by omega
        have hsub : n - 1 - (n - 1 - r.1) = r.1 := by omega
        simp [dirPrefixOfNat, hne0, hsub]
        rfl
      rw [hsum_eq]
      exact sum_nat_bits_eq (n - 1) i.1 i.2
    | inr i =>
      have h0 : dirPrefixNeg n i.1 ⟨0, hn⟩ = false := by simp [dirPrefixNeg, dirPrefixOfNat]
      simp only [h0, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq]
      have hneg : (fun k => !(dirPrefixNeg n i.1 k)) = dirPrefixOfNat n i.1 := by
        funext k; simp [dirPrefixNeg]
      rw [hneg]
      ext
      dsimp [idxOfPosPrefix]
      have hsum_eq :
          (∑ r : Fin (n - 1),
            if dirPrefixOfNat n i.1 ⟨n - 1 - r.1, by omega⟩ then 2 ^ r.1 else 0) =
          ∑ r : Fin (n - 1), if (i.1 / 2 ^ r.1) % 2 = 1 then 2 ^ r.1 else 0 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have hne0 : n - 1 - r.1 ≠ 0 := by omega
        have hsub : n - 1 - (n - 1 - r.1) = r.1 := by omega
        simp [dirPrefixOfNat, hne0, hsub]
        rfl
      rw [hsum_eq]
      exact sum_nat_bits_eq (n - 1) i.1 i.2
  right_inv g := by
    have hpos : ∀ h : Fin n → Bool, h ⟨0, hn⟩ = true →
        dirPrefixOfNat n (idxOfPosPrefix n h).1 = h := by
      intro h hh0
      funext k
      by_cases hk : k.1 = 0
      · have hk' : k = ⟨0, hn⟩ := Fin.ext hk
        rw [hk', hh0]; simp [dirPrefixOfNat]
      · simp only [dirPrefixOfNat, hk, ↓reduceIte]
        let r : Fin (n - 1) := ⟨n - 1 - k.1, by omega⟩
        have hbit := sum_bool_pow_bit (n - 1) (fun j => h ⟨n - 1 - j.1, by omega⟩) r
        have hidx : (idxOfPosPrefix n h).1 =
            ∑ j : Fin (n - 1), if h ⟨n - 1 - j.1, by omega⟩ then 2 ^ j.1 else 0 := rfl
        have hfin : (⟨n - 1 - r.1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp [r]; omega)
        rw [hfin] at hbit
        change Nat.beq (((idxOfPosPrefix n h).1 / 2 ^ r.1) % 2) 1 = h k
        rw [hidx, hbit]
        cases h k <;> rfl
    cases hg0 : g ⟨0, hn⟩
    · simp only [hg0, Bool.false_eq_true, ↓reduceIte]
      have hneg0 : (fun k => !(g k)) ⟨0, hn⟩ = true := by simp [hg0]
      have h1 := hpos (fun k => !(g k)) hneg0
      funext k
      simp only [dirPrefixNeg]
      have h1k := congrFun h1 k
      rw [h1k, Bool.not_not]
    · simp only [hg0, ↓reduceIte]
      exact hpos g hg0

end PrefixBijection

section DirHalfBounds

private lemma dirHalfNat_go_neg (n : ℕ) (g₁ g₂ : Fin n → Bool) :
    ∀ d t : ℕ, n - t = d → ∀ p₁ p₂ : ℤ,
      dirHalfNat.go n (fun k => !(g₁ k)) (fun k => !(g₂ k)) t (-p₁) (-p₂) =
        dirHalfNat.go n g₂ g₁ t p₂ p₁ := by
  intro d
  induction d with
  | zero =>
    intro t ht p₁ p₂
    have hnot : ¬ t < n := by omega
    rw [dirHalfNat.go, dirHalfNat.go]
    simp only [hnot, ↓reduceDIte]
    congr 1; omega
  | succ d ih =>
    intro t ht p₁ p₂
    have hlt : t < n := by omega
    rw [dirHalfNat.go, dirHalfNat.go]
    simp only [hlt, ↓reduceDIte]
    have hs1 : stepInt (!(g₁ ⟨t, hlt⟩)) = -stepInt (g₁ ⟨t, hlt⟩) := by
      cases g₁ ⟨t, hlt⟩ <;> rfl
    have hs2 : stepInt (!(g₂ ⟨t, hlt⟩)) = -stepInt (g₂ ⟨t, hlt⟩) := by
      cases g₂ ⟨t, hlt⟩ <;> rfl
    rw [hs1, hs2]
    have hcond : (-p₁ + -stepInt (g₁ ⟨t, hlt⟩) = 2 + (-p₂ + -stepInt (g₂ ⟨t, hlt⟩))) ↔
        (p₂ + stepInt (g₂ ⟨t, hlt⟩) = 2 + (p₁ + stepInt (g₁ ⟨t, hlt⟩))) := by
      omega
    by_cases hc : p₂ + stepInt (g₂ ⟨t, hlt⟩) = 2 + (p₁ + stepInt (g₁ ⟨t, hlt⟩))
    · have hc' : -p₁ + -stepInt (g₁ ⟨t, hlt⟩) = 2 + (-p₂ + -stepInt (g₂ ⟨t, hlt⟩)) := hcond.mpr hc
      simp only [hc, hc', ↓reduceIte]
    · have hc' : ¬ (-p₁ + -stepInt (g₁ ⟨t, hlt⟩) = 2 + (-p₂ + -stepInt (g₂ ⟨t, hlt⟩))) := by
        rwa [hcond]
      simp only [hc, hc', ↓reduceIte]
      have heq1 : -p₁ + -stepInt (g₁ ⟨t, hlt⟩) = -(p₁ + stepInt (g₁ ⟨t, hlt⟩)) := by ring
      have heq2 : -p₂ + -stepInt (g₂ ⟨t, hlt⟩) = -(p₂ + stepInt (g₂ ⟨t, hlt⟩)) := by ring
      rw [heq1, heq2]
      exact ih (t + 1) (by omega) _ _

lemma dirHalfNat_neg_neg (n : ℕ) (g₁ g₂ : Fin n → Bool) :
    dirHalfNat n (fun k => !(g₁ k)) (fun k => !(g₂ k)) = dirHalfNat n g₂ g₁ := by
  simpa [dirHalfNat] using dirHalfNat_go_neg n g₁ g₂ n 0 (by omega) 0 0

private lemma gridDelta_even (ω₁ ω₂ : GridSeq) (j : ℕ) :
    (2 + gridIntPos ω₂ j - gridIntPos ω₁ j) % 2 = 0 := by
  have hp1 := gridIntPos_parity ω₁ j
  have hp2 := gridIntPos_parity ω₂ j
  omega

private lemma gridDelta_step (ω₁ ω₂ : GridSeq) (j : ℕ) :
    (2 + gridIntPos ω₂ (j + 1) - gridIntPos ω₁ (j + 1)) -
      (2 + gridIntPos ω₂ j - gridIntPos ω₁ j) ≥ -2 := by
  rw [gridIntPos_succ, gridIntPos_succ]
  cases ω₁ j <;> cases ω₂ j <;> simp [stepInt] <;> omega

private lemma gridToPure_no_meet_lt (ω₁ ω₂ : GridSeq) (m : ℕ)
    (hpos : ∀ j ≤ m, 0 < 2 + gridIntPos ω₂ j - gridIntPos ω₁ j)
    {r : NNReal} (hr : (gridToPure ω₁).pos r = 2 + (gridToPure ω₂).pos r) :
    ((m + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by
  by_contra hlt
  push Not at hlt
  set j : ℕ := ⌊(r : ℝ)⌋₊
  have hj_le : (j : ℝ) ≤ (r : ℝ) := Nat.floor_le r.coe_nonneg
  have hr_lt : (r : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one (r : ℝ)
  have hj_m : j ≤ m := by
    have : (j : ℝ) < ((m + 1 : ℕ) : ℝ) := lt_of_le_of_lt hj_le hlt
    have : j < m + 1 := by exact_mod_cast this
    omega
  have hΔj_pos : 0 < 2 + gridIntPos ω₂ j - gridIntPos ω₁ j := hpos j hj_m
  have hΔj_ev : (2 + gridIntPos ω₂ j - gridIntPos ω₁ j) % 2 = 0 := gridDelta_even ω₁ ω₂ j
  have hΔj_ge2 : 2 ≤ 2 + gridIntPos ω₂ j - gridIntPos ω₁ j := by omega
  have hstep := gridDelta_step ω₁ ω₂ j
  have hΔj1_ge0 : 0 ≤ 2 + gridIntPos ω₂ (j + 1) - gridIntPos ω₁ (j + 1) := by omega
  have h1 := gridPosReal_Icc ω₁ j hj_le (le_of_lt hr_lt)
  have h2 := gridPosReal_Icc ω₂ j hj_le (le_of_lt hr_lt)
  change gridPosReal ω₁ r = 2 + gridPosReal ω₂ r at hr
  rw [h1, h2] at hr
  set θ : ℝ := (r : ℝ) - (j : ℝ)
  have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
  have hθ1 : 0 < 1 - θ := by dsimp [θ]; linarith
  have hlin :
      (1 - θ) * ((2 + gridIntPos ω₂ j - gridIntPos ω₁ j : ℤ) : ℝ) +
        θ * ((2 + gridIntPos ω₂ (j + 1) - gridIntPos ω₁ (j + 1) : ℤ) : ℝ) = 0 := by
    simp only [gridIntPos_succ, Int.cast_add, Int.cast_sub, Int.cast_ofNat, stepInt_cast]
    dsimp [θ]
    linarith
  have hΔj_r : (2 : ℝ) ≤ ((2 + gridIntPos ω₂ j - gridIntPos ω₁ j : ℤ) : ℝ) := by
    exact_mod_cast hΔj_ge2
  have hΔj1_r : (0 : ℝ) ≤ ((2 + gridIntPos ω₂ (j + 1) - gridIntPos ω₁ (j + 1) : ℤ) : ℝ) := by
    exact_mod_cast hΔj1_ge0
  nlinarith

private lemma ennreal_mul_div_cancel_left {a : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤) (x : ℝ≥0∞) :
    a * x / a = x := by
  rw [div_eq_mul_inv, mul_comm a x, mul_assoc, ENNReal.mul_inv_cancel ha0 hat, mul_one]

private lemma dirHalfNat_go_le_orientedMeetingTime (n : ℕ) (g₁ g₂ : Fin n → Bool)
    (ω₁ ω₂ : GridSeq)
    (h₁ : ∀ k : Fin n, ω₁ k.1 = g₁ k) (h₂ : ∀ k : Fin n, ω₂ k.1 = g₂ k) :
    ∀ d t : ℕ, t ≤ n → n - t = d →
      (∀ j ≤ t, 0 < 2 + gridIntPos ω₂ j - gridIntPos ω₁ j) →
      ((dirHalfNat.go n g₁ g₂ t (gridIntPos ω₁ t) (gridIntPos ω₂ t) : ℕ) : ℝ≥0∞) / 2 ≤
        orientedMeetingTime 1 1 (gridToPure ω₁) (gridToPure ω₂) := by
  intro d
  induction d with
  | zero =>
    intro t ht hd hpos
    obtain rfl : t = n := by omega
    rw [dirHalfNat.go]
    simp only [lt_irrefl, ↓reduceDIte]
    have hΔn : 0 < 2 + gridIntPos ω₂ t - gridIntPos ω₁ t := hpos t le_rfl
    have hnn : 0 ≤ 2 * (t : ℤ) + 2 + gridIntPos ω₂ t - gridIntPos ω₁ t := by omega
    refine le_sInf ?_
    rintro s ⟨r, rfl, hmeet⟩
    have hr : (gridToPure ω₁).pos r = 2 + (gridToPure ω₂).pos r := by linarith
    have hr_ge_succ : ((t + 1 : ℕ) : ℝ) ≤ (r : ℝ) := gridToPure_no_meet_lt ω₁ ω₂ t hpos hr
    have hr_ge_n : (t : ℝ) ≤ (r : ℝ) := by
      have : (t : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact le_trans this hr_ge_succ
    have hlip1 := (gridToPure ω₁).dist_pos_le r (t : NNReal)
    have hlip2 := (gridToPure ω₂).dist_pos_le r (t : NNReal)
    rw [gridToPure_nat] at hlip1 hlip2
    have habs : |(r : ℝ) - ((t : NNReal) : ℝ)| = (r : ℝ) - (t : ℝ) := by
      rw [NNReal.coe_natCast, abs_of_nonneg (sub_nonneg.mpr hr_ge_n)]
    rw [habs] at hlip1 hlip2
    have h1_hi := (abs_le.mp hlip1).2
    have h2_lo := (abs_le.mp hlip2).1
    have hreal :
        (((2 * (t : ℤ) + 2 + gridIntPos ω₂ t - gridIntPos ω₁ t).toNat : ℕ) : ℝ) / 2 ≤ (r : ℝ) := by
      have hcast :
          (((2 * (t : ℤ) + 2 + gridIntPos ω₂ t - gridIntPos ω₁ t).toNat : ℕ) : ℝ) =
            2 * (t : ℝ) + 2 + (gridIntPos ω₂ t : ℝ) - (gridIntPos ω₁ t : ℝ) := by
        have hz : ((2 * (t : ℤ) + 2 + gridIntPos ω₂ t - gridIntPos ω₁ t).toNat : ℤ) =
            2 * (t : ℤ) + 2 + gridIntPos ω₂ t - gridIntPos ω₁ t := Int.toNat_of_nonneg hnn
        have hz' := congrArg (Int.cast (R := ℝ)) hz
        simpa only [Int.cast_natCast, Int.cast_add, Int.cast_sub, Int.cast_mul,
          Int.cast_ofNat] using hz'
      rw [hcast]
      linarith
    have henn :
        (((2 * (t : ℤ) + 2 + gridIntPos ω₂ t - gridIntPos ω₁ t).toNat : ℕ) : ℝ≥0∞) / 2 =
          ENNReal.ofReal
            ((((2 * (t : ℤ) + 2 + gridIntPos ω₂ t - gridIntPos ω₁ t).toNat : ℕ) : ℝ) / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_natCast,
        ENNReal.ofReal_ofNat]
    rw [henn]
    calc ENNReal.ofReal
            ((((2 * (t : ℤ) + 2 + gridIntPos ω₂ t - gridIntPos ω₁ t).toNat : ℕ) : ℝ) / 2)
        ≤ ENNReal.ofReal (r : ℝ) := ENNReal.ofReal_le_ofReal hreal
      _ = (r : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  | succ d ih =>
    intro t ht hd hpos
    have hlt : t < n := by omega
    rw [dirHalfNat.go]
    simp only [hlt, ↓reduceDIte]
    have hp1 : gridIntPos ω₁ t + stepInt (g₁ ⟨t, hlt⟩) = gridIntPos ω₁ (t + 1) := by
      rw [gridIntPos_succ, h₁ ⟨t, hlt⟩]
    have hp2 : gridIntPos ω₂ t + stepInt (g₂ ⟨t, hlt⟩) = gridIntPos ω₂ (t + 1) := by
      rw [gridIntPos_succ, h₂ ⟨t, hlt⟩]
    rw [hp1, hp2]
    by_cases hmeet_next : gridIntPos ω₁ (t + 1) = 2 + gridIntPos ω₂ (t + 1)
    · simp only [hmeet_next, ↓reduceIte]
      have hdiv : ((2 * (t + 1) : ℕ) : ℝ≥0∞) / 2 = ((t + 1 : ℕ) : ℝ≥0∞) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        exact ennreal_mul_div_cancel_left (by norm_num) (by norm_num) _
      rw [hdiv]
      refine le_sInf ?_
      rintro s ⟨r, rfl, hmeet⟩
      have hr : (gridToPure ω₁).pos r = 2 + (gridToPure ω₂).pos r := by linarith
      have hr_ge : ((t + 1 : ℕ) : ℝ) ≤ (r : ℝ) := gridToPure_no_meet_lt ω₁ ω₂ t hpos hr
      have hr_nn : ((t + 1 : ℕ) : NNReal) ≤ r := hr_ge
      simpa using ENNReal.coe_le_coe.mpr hr_nn
    · simp only [hmeet_next, ↓reduceIte]
      refine ih (t + 1) (by omega) (by omega) ?_
      intro j hj
      by_cases hjt : j ≤ t
      · exact hpos j hjt
      · have hj_eq : j = t + 1 := by omega
        subst hj_eq
        have hΔt : 0 < 2 + gridIntPos ω₂ t - gridIntPos ω₁ t := hpos t le_rfl
        have hΔt_ev := gridDelta_even ω₁ ω₂ t
        have hstep := gridDelta_step ω₁ ω₂ t
        omega

lemma dirHalfNat_le_orientedMeetingTime (n : ℕ) (g₁ g₂ : Fin n → Bool)
    (ω₁ ω₂ : GridSeq)
    (h₁ : ∀ k : Fin n, ω₁ k.1 = g₁ k) (h₂ : ∀ k : Fin n, ω₂ k.1 = g₂ k) :
    ((dirHalfNat n g₁ g₂ : ℕ) : ℝ≥0∞) / 2 ≤
      orientedMeetingTime 1 1 (gridToPure ω₁) (gridToPure ω₂) := by
  have h0 : ∀ j ≤ 0, 0 < 2 + gridIntPos ω₂ j - gridIntPos ω₁ j := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp
  simpa [dirHalfNat] using
    dirHalfNat_go_le_orientedMeetingTime n g₁ g₂ ω₁ ω₂ h₁ h₂ n 0 (Nat.zero_le n) (by omega) h0

lemma dirHalfNat_sum_le_dirMeetingTime (n : ℕ) (g₁ g₂ : Fin n → Bool)
    (ω₁ ω₂ : GridSeq)
    (h₁ : ∀ k : Fin n, ω₁ k.1 = g₁ k) (h₂ : ∀ k : Fin n, ω₂ k.1 = g₂ k) :
    ((dirHalfNat n g₁ g₂ + dirHalfNat n g₂ g₁ : ℕ) : ℝ≥0∞) / 4 ≤
      dirMeetingTime (gridToPure ω₁) (gridToPure ω₂) := by
  unfold dirMeetingTime
  have hb1 := dirHalfNat_le_orientedMeetingTime n g₁ g₂ ω₁ ω₂ h₁ h₂
  have hb2 := dirHalfNat_le_orientedMeetingTime n g₂ g₁ ω₂ ω₁ h₂ h₁
  have hsum :
      ((dirHalfNat n g₁ g₂ + dirHalfNat n g₂ g₁ : ℕ) : ℝ≥0∞) / 4 =
        (((dirHalfNat n g₁ g₂ : ℕ) : ℝ≥0∞) / 2 + ((dirHalfNat n g₂ g₁ : ℕ) : ℝ≥0∞) / 2) / 2 := by
    rw [← ENNReal.add_div, Nat.cast_add, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      mul_assoc, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  rw [hsum]
  exact ENNReal.div_le_div_right (add_le_add hb1 hb2) 2

end DirHalfBounds

section ShiftAndCylinders

/-- Shift a grid sequence forward by `n` steps. -/
def shiftGrid (n : ℕ) (ω : GridSeq) : GridSeq :=
  fun k => ω (n + k)

lemma measurable_shiftGrid (n : ℕ) : Measurable (shiftGrid n) := by
  rw [measurable_pi_iff]
  intro k
  exact measurable_pi_apply (n + k)

lemma gridIntPos_shiftGrid (n : ℕ) (ω : GridSeq) (k : ℕ) :
    gridIntPos ω (n + k) = gridIntPos ω n + gridIntPos (shiftGrid n ω) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, gridIntPos_succ, gridIntPos_succ, ih]
    dsimp [shiftGrid]
    ring

lemma gridToPure_add_nat (n : ℕ) (ω : GridSeq) (t : NNReal) :
    (gridToPure ω).pos ((n : NNReal) + t) =
      (gridIntPos ω n : ℝ) + (gridToPure (shiftGrid n ω)).pos t := by
  change gridPosReal ω ((n : NNReal) + t) =
    (gridIntPos ω n : ℝ) + gridPosReal (shiftGrid n ω) t
  unfold gridPosReal
  have hcoe : (((n : NNReal) + t : NNReal) : ℝ) = (n : ℝ) + (t : ℝ) := by
    rw [NNReal.coe_add, NNReal.coe_natCast]
  have hfl : ⌊((n : ℝ) + (t : ℝ))⌋₊ = n + ⌊(t : ℝ)⌋₊ := by
    rw [add_comm, Nat.floor_add_natCast t.coe_nonneg, add_comm]
  rw [hcoe, hfl, gridIntPos_shiftGrid, Int.cast_add]
  dsimp [shiftGrid]
  push_cast
  ring

lemma orientedMeetingTime_shiftGrid_of_agree (n : ℕ) (ω₁ ω₂ : GridSeq)
    (hagree : ∀ k < n, ω₁ k = ω₂ k) :
    orientedMeetingTime 1 1 (gridToPure ω₁) (gridToPure ω₂) =
      (n : ℝ≥0∞) + orientedMeetingTime 1 1 (gridToPure (shiftGrid n ω₁)) (gridToPure (shiftGrid n ω₂)) := by
  have hpos_eq : ∀ j ≤ n, gridIntPos ω₁ j = gridIntPos ω₂ j := fun j hj =>
    gridIntPos_congr fun k hk => hagree k (lt_of_lt_of_le hk hj)
  have hpos_n : gridIntPos ω₁ n = gridIntPos ω₂ n := hpos_eq n le_rfl
  refine le_antisymm ?_ ?_
  · by_cases htop : orientedMeetingTime 1 1 (gridToPure (shiftGrid n ω₁)) (gridToPure (shiftGrid n ω₂)) = ⊤
    · rw [htop, add_top]; exact le_top
    · obtain ⟨t₀, ht₀_eq, ht₀_meet⟩ :=
        orientedMeetingTime_attained (lt_top_iff_ne_top.mpr htop)
      rw [ht₀_eq]
      have hmeet_add :
          1 * (gridToPure ω₁).pos ((n : NNReal) + t₀) =
            2 + 1 * (gridToPure ω₂).pos ((n : NNReal) + t₀) := by
        rw [gridToPure_add_nat, gridToPure_add_nat, hpos_n]
        linarith
      have hle := orientedMeetingTime_le_of_eq hmeet_add
      simpa [ENNReal.coe_add] using hle
  · refine le_sInf ?_
    rintro s ⟨r, rfl, hmeet⟩
    have hr : (gridToPure ω₁).pos r = 2 + (gridToPure ω₂).pos r := by linarith
    have hpos_lt : ∀ j ≤ n, 0 < 2 + gridIntPos ω₂ j - gridIntPos ω₁ j := fun j hj => by
      rw [hpos_eq j hj]; omega
    have hr_ge_succ : ((n + 1 : ℕ) : ℝ) ≤ (r : ℝ) := gridToPure_no_meet_lt ω₁ ω₂ n hpos_lt hr
    have hr_ge_n : (n : NNReal) ≤ r := by
      change (n : ℝ) ≤ (r : ℝ)
      have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact le_trans this hr_ge_succ
    let t₀ : NNReal := r - (n : NNReal)
    have hr_split : (n : NNReal) + t₀ = r := add_tsub_cancel_of_le hr_ge_n
    have hmeet_shift :
        1 * (gridToPure (shiftGrid n ω₁)).pos t₀ =
          2 + 1 * (gridToPure (shiftGrid n ω₂)).pos t₀ := by
      have h1 := gridToPure_add_nat n ω₁ t₀
      have h2 := gridToPure_add_nat n ω₂ t₀
      rw [hr_split] at h1 h2
      rw [hpos_n] at h1
      linarith
    have hle := orientedMeetingTime_le_of_eq hmeet_shift
    calc (n : ℝ≥0∞) + orientedMeetingTime 1 1 (gridToPure (shiftGrid n ω₁)) (gridToPure (shiftGrid n ω₂))
        ≤ (n : ℝ≥0∞) + (t₀ : ℝ≥0∞) := add_le_add le_rfl hle
      _ = (((n : NNReal) + t₀ : NNReal) : ℝ≥0∞) := by simp [ENNReal.coe_add]
      _ = (r : ℝ≥0∞) := by rw [hr_split]

lemma dirMeetingTime_shiftGrid_of_agree (n : ℕ) (ω₁ ω₂ : GridSeq)
    (hagree : ∀ k < n, ω₁ k = ω₂ k) :
    dirMeetingTime (gridToPure ω₁) (gridToPure ω₂) =
      (n : ℝ≥0∞) + dirMeetingTime (gridToPure (shiftGrid n ω₁)) (gridToPure (shiftGrid n ω₂)) := by
  unfold dirMeetingTime
  rw [orientedMeetingTime_shiftGrid_of_agree n ω₁ ω₂ hagree,
    orientedMeetingTime_shiftGrid_of_agree n ω₂ ω₁ (fun k hk => (hagree k hk).symm)]
  set a := orientedMeetingTime 1 1 (gridToPure (shiftGrid n ω₁)) (gridToPure (shiftGrid n ω₂))
  set b := orientedMeetingTime 1 1 (gridToPure (shiftGrid n ω₂)) (gridToPure (shiftGrid n ω₁))
  have h1 : (n : ℝ≥0∞) + a + ((n : ℝ≥0∞) + b) = 2 * (n : ℝ≥0∞) + (a + b) := by
    rw [two_mul]; ring
  rw [h1, ENNReal.add_div, ennreal_mul_div_cancel_left (by norm_num) (by norm_num)]

/-- Cylinder set of grid sequences whose first `n` steps equal `g : Fin n → Bool`. -/
def cyl (n : ℕ) (g : Fin n → Bool) : Set GridSeq :=
  { ω : GridSeq | (fun k : Fin n => ω k.1) = g }

lemma measurableSet_cyl (n : ℕ) (g : Fin n → Bool) : MeasurableSet (cyl n g) := by
  have heq : cyl n g = ⋂ k : Fin n, (fun ω : GridSeq => ω k.1) ⁻¹' {g k} := by
    ext ω
    simp only [cyl, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h k => congrFun h k, fun h => funext h⟩
  rw [heq]
  exact MeasurableSet.iInter fun k =>
    (measurable_pi_apply k.1) (MeasurableSet.singleton (g k))

lemma cyl_pairwiseDisjoint (n : ℕ) :
    Set.PairwiseDisjoint (Finset.univ : Finset (Fin n → Bool)) (cyl n) := by
  intro g₁ _ g₂ _ hne
  rw [Function.onFun, Set.disjoint_iff]
  rintro ω ⟨h1, h2⟩
  exact hne (h1.symm.trans h2)

lemma biUnion_cyl (n : ℕ) :
    (⋃ g ∈ (Finset.univ : Finset (Fin n → Bool)), cyl n g) = Set.univ := by
  ext ω
  simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨fun k => ω k.1, rfl⟩

lemma dirExpectedTime_gridMap (μ : Measure GridSeq) [IsProbabilityMeasure μ] :
    dirExpectedTime
      ⟨μ.map gridToPure, inferInstance⟩ =
      ∫⁻ ω₁, (∫⁻ ω₂, dirMeetingTime (gridToPure ω₁) (gridToPure ω₂) ∂μ) ∂μ := by
  unfold dirExpectedTime
  have : IsProbabilityMeasure (μ.map gridToPure) :=
    inferInstance
  rw [lintegral_prod _ measurable_dirMeetingTime.aemeasurable]
  have hinner : ∀ s₁ : PureStrategy,
      ∫⁻ s₂, dirMeetingTime s₁ s₂ ∂(μ.map gridToPure) =
        ∫⁻ ω₂, dirMeetingTime s₁ (gridToPure ω₂) ∂μ := fun s₁ =>
    lintegral_map
      (measurable_dirMeetingTime.comp (Measurable.prodMk measurable_const measurable_id))
      measurable_gridToPure
  simp_rw [hinner]
  have houter : Measurable (fun s₁ : PureStrategy =>
      ∫⁻ ω₂, dirMeetingTime s₁ (gridToPure ω₂) ∂μ) :=
    (measurable_dirMeetingTime.comp
      (measurable_fst.prodMk (measurable_gridToPure.comp measurable_snd))).lintegral_prod_right'
  exact lintegral_map houter measurable_gridToPure

/-- Full `2^n × 2^n` matrix `4 * L_n^{dir}` indexed directly by `Fin n → Bool`. -/
def dirM4 (n : ℕ) (g₁ g₂ : Fin n → Bool) : ℕ :=
  if g₁ = g₂ then 4 * n else dirHalfNat n g₁ g₂ + dirHalfNat n g₂ g₁

private lemma measurable_gridPairToPure :
    Measurable (fun p : GridSeq × GridSeq => (gridToPure p.1, gridToPure p.2)) :=
  (measurable_gridToPure.comp measurable_fst).prodMk (measurable_gridToPure.comp measurable_snd)

private lemma measurable_gridDirMeeting :
    Measurable (fun p : GridSeq × GridSeq => dirMeetingTime (gridToPure p.1) (gridToPure p.2)) := by
  have h := measurable_dirMeetingTime.comp measurable_gridPairToPure
  exact h

/-- Han–Du–Vera–Zuluaga (2008) Lemma 4 finite-horizon inequality for any probability measure
on `GridSeq` (without assuming existence of an optimal strategy). -/
lemma dirExpectedTime_gridMap_ge_finiteHorizon (n : ℕ) (μ : Measure GridSeq)
    [IsProbabilityMeasure μ] :
    (∑ g₁ : Fin n → Bool, ∑ g₂ : Fin n → Bool,
        (((dirM4 n g₁ g₂ : ℕ) : ℝ≥0∞) / 4) * (μ (cyl n g₁) * μ (cyl n g₂))) +
      directedRendezvousValue * (∑ g : Fin n → Bool, μ (cyl n g) * μ (cyl n g)) ≤
      dirExpectedTime
        ⟨μ.map gridToPure, inferInstance⟩ := by
  rw [dirExpectedTime_gridMap μ]
  let f : GridSeq → GridSeq → ℝ≥0∞ := fun ω₁ ω₂ => dirMeetingTime (gridToPure ω₁) (gridToPure ω₂)
  have hf_meas : Measurable (fun p : GridSeq × GridSeq => f p.1 p.2) := measurable_gridDirMeeting
  have hf_right : ∀ ω₁, Measurable (fun ω₂ => f ω₁ ω₂) := fun ω₁ => by
    have h := hf_meas.comp (Measurable.prodMk (measurable_const (a := ω₁)) measurable_id)
    exact h
  have hinner_split : ∀ ω₁ : GridSeq,
      ∫⁻ ω₂, f ω₁ ω₂ ∂μ = ∑ g₂ : Fin n → Bool, ∫⁻ ω₂ in cyl n g₂, f ω₁ ω₂ ∂μ := by
    intro ω₁
    rw [← setLIntegral_univ, ← biUnion_cyl n]
    exact lintegral_biUnion_finset (cyl_pairwiseDisjoint n) (fun g _ => measurableSet_cyl n g) _
  change _ ≤ ∫⁻ ω₁, (∫⁻ ω₂, f ω₁ ω₂ ∂μ) ∂μ
  simp_rw [hinner_split]
  have houter_meas : ∀ g₂ : Fin n → Bool,
      Measurable (fun ω₁ : GridSeq => ∫⁻ ω₂ in cyl n g₂, f ω₁ ω₂ ∂μ) := fun g₂ =>
    hf_meas.lintegral_prod_right'
  have houter_split :
      ∫⁻ ω₁, (∑ g₂ : Fin n → Bool, ∫⁻ ω₂ in cyl n g₂, f ω₁ ω₂ ∂μ) ∂μ =
        ∑ g₁ : Fin n → Bool, ∑ g₂ : Fin n → Bool,
          ∫⁻ ω₁ in cyl n g₁, (∫⁻ ω₂ in cyl n g₂, f ω₁ ω₂ ∂μ) ∂μ := by
    rw [← setLIntegral_univ, ← biUnion_cyl n,
      lintegral_biUnion_finset (cyl_pairwiseDisjoint n) (fun g _ => measurableSet_cyl n g) _]
    refine Finset.sum_congr rfl fun g₁ _ => ?_
    exact lintegral_finsetSum _ (fun g₂ _ => houter_meas g₂)
  rw [houter_split]
  have hblock : ∀ g₁ g₂ : Fin n → Bool,
      (((dirM4 n g₁ g₂ : ℕ) : ℝ≥0∞) / 4) * (μ (cyl n g₁) * μ (cyl n g₂)) +
        (if g₁ = g₂ then directedRendezvousValue * (μ (cyl n g₁) * μ (cyl n g₂)) else 0) ≤
      ∫⁻ ω₁ in cyl n g₁, (∫⁻ ω₂ in cyl n g₂, f ω₁ ω₂ ∂μ) ∂μ := by
    intro g₁ g₂
    by_cases heq : g₁ = g₂
    · subst heq
      simp only [dirM4, ↓reduceIte]
      have h4n : ((4 * n : ℕ) : ℝ≥0∞) / 4 = (n : ℝ≥0∞) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        exact ennreal_mul_div_cancel_left (by norm_num) (by norm_num) _
      rw [h4n]
      by_cases hzero : μ (cyl n g₁) = 0
      · simp [hzero]
      · have htop : μ (cyl n g₁) ≠ ⊤ := measure_ne_top μ (cyl n g₁)
        let ν : Measure GridSeq := μ.restrict (cyl n g₁)
        let μg : Measure GridSeq := (μ (cyl n g₁))⁻¹ • (ν.map (shiftGrid n))
        have hμg_prob : IsProbabilityMeasure μg := by
          refine ⟨?_⟩
          simp only [μg, Measure.coe_smul, Pi.smul_apply, smul_eq_mul,
            Measure.map_apply (measurable_shiftGrid n) MeasurableSet.univ, Set.preimage_univ,
            ν, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
          exact ENNReal.inv_mul_cancel hzero htop
        have hν_map : ν.map (shiftGrid n) = μ (cyl n g₁) • μg := by
          simp only [μg, smul_smul, ENNReal.mul_inv_cancel hzero htop, one_smul]
        have hν_univ : ν Set.univ = μ (cyl n g₁) := by
          simp [ν]
        have hstep1 :
            ∫⁻ ω₁, (∫⁻ ω₂, f ω₁ ω₂ ∂ν) ∂ν =
              (n : ℝ≥0∞) * (μ (cyl n g₁) * μ (cyl n g₁)) +
                ∫⁻ ω₁, (∫⁻ ω₂, f (shiftGrid n ω₁) (shiftGrid n ω₂) ∂ν) ∂ν := by
          have hae_outer :
              (fun ω₁ => ∫⁻ ω₂, f ω₁ ω₂ ∂ν) =ᵐ[ν]
                (fun ω₁ => (n : ℝ≥0∞) * μ (cyl n g₁) +
                  ∫⁻ ω₂, f (shiftGrid n ω₁) (shiftGrid n ω₂) ∂ν) := by
            filter_upwards [ae_restrict_mem (measurableSet_cyl n g₁)] with ω₁ hω₁
            have hae_inner :
                (fun ω₂ => f ω₁ ω₂) =ᵐ[ν]
                  (fun ω₂ => (n : ℝ≥0∞) + f (shiftGrid n ω₁) (shiftGrid n ω₂)) := by
              filter_upwards [ae_restrict_mem (measurableSet_cyl n g₁)] with ω₂ hω₂
              have hagree : ∀ k < n, ω₁ k = ω₂ k := fun k hk => by
                have h1k := congrFun hω₁ ⟨k, hk⟩
                have h2k := congrFun hω₂ ⟨k, hk⟩
                exact h1k.trans h2k.symm
              exact dirMeetingTime_shiftGrid_of_agree n ω₁ ω₂ hagree
            rw [lintegral_congr_ae hae_inner, lintegral_add_left measurable_const,
              lintegral_const, hν_univ]
          rw [lintegral_congr_ae hae_outer, lintegral_add_left measurable_const,
            lintegral_const, hν_univ, mul_assoc]
        have hstep2 :
            ∫⁻ ω₁, (∫⁻ ω₂, f (shiftGrid n ω₁) (shiftGrid n ω₂) ∂ν) ∂ν =
              (μ (cyl n g₁) * μ (cyl n g₁)) *
                dirExpectedTime
                  ⟨μg.map gridToPure,
                    inferInstance⟩ := by
          have hmap_inner : ∀ ω₁ : GridSeq,
              ∫⁻ ω₂, f (shiftGrid n ω₁) (shiftGrid n ω₂) ∂ν =
                ∫⁻ ω₂, f (shiftGrid n ω₁) ω₂ ∂(ν.map (shiftGrid n)) := fun ω₁ =>
            (lintegral_map (hf_right (shiftGrid n ω₁)) (measurable_shiftGrid n)).symm
          simp_rw [hmap_inner]
          have hmeas_outer :
              Measurable (fun ω₁ : GridSeq => ∫⁻ ω₂, f ω₁ ω₂ ∂(ν.map (shiftGrid n))) :=
            hf_meas.lintegral_prod_right'
          rw [← lintegral_map hmeas_outer (measurable_shiftGrid n), hν_map]
          simp only [lintegral_smul_measure, smul_eq_mul]
          have hmeas_g : Measurable (fun ω₁ : GridSeq => ∫⁻ ω₂, f ω₁ ω₂ ∂μg) :=
            hf_meas.lintegral_prod_right'
          rw [lintegral_const_mul _ hmeas_g, ← mul_assoc, ← dirExpectedTime_gridMap μg]
        change (n : ℝ≥0∞) * (μ (cyl n g₁) * μ (cyl n g₁)) +
            directedRendezvousValue * (μ (cyl n g₁) * μ (cyl n g₁)) ≤
          ∫⁻ ω₁, (∫⁻ ω₂, f ω₁ ω₂ ∂ν) ∂ν
        rw [hstep1, hstep2]
        have hinf : directedRendezvousValue ≤
            dirExpectedTime
              ⟨μg.map gridToPure,
                inferInstance⟩ :=
          iInf_le (fun x : MixedStrategy => dirExpectedTime x) _
        rw [mul_comm (μ (cyl n g₁) * μ (cyl n g₁))]
        exact add_le_add le_rfl (mul_le_mul' hinf le_rfl)
    · simp only [dirM4, heq, ↓reduceIte, add_zero]
      set c : ℝ≥0∞ := ((dirHalfNat n g₁ g₂ + dirHalfNat n g₂ g₁ : ℕ) : ℝ≥0∞) / 4
      have hinner_ge :
          (fun _ : GridSeq => c * μ (cyl n g₂)) ≤ᵐ[μ.restrict (cyl n g₁)]
            (fun ω₁ => ∫⁻ ω₂ in cyl n g₂, f ω₁ ω₂ ∂μ) := by
        filter_upwards [ae_restrict_mem (measurableSet_cyl n g₁)] with ω₁ hω₁
        have hconst : c * μ (cyl n g₂) = ∫⁻ _ in cyl n g₂, c ∂μ :=
          (setLIntegral_const (cyl n g₂) c).symm
        rw [hconst]
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem (measurableSet_cyl n g₂)] with ω₂ hω₂
        exact dirHalfNat_sum_le_dirMeetingTime n g₁ g₂ ω₁ ω₂
          (fun k => congrFun hω₁ k) (fun k => congrFun hω₂ k)
      have houter_ge := lintegral_mono_ae hinner_ge
      rw [setLIntegral_const] at houter_ge
      calc c * (μ (cyl n g₁) * μ (cyl n g₂))
          = c * μ (cyl n g₂) * μ (cyl n g₁) := by ring
        _ ≤ ∫⁻ ω₁ in cyl n g₁, (∫⁻ ω₂ in cyl n g₂, f ω₁ ω₂ ∂μ) ∂μ := houter_ge
  have hsum_all := Finset.sum_le_sum fun g₁ (_ : g₁ ∈ Finset.univ) =>
    Finset.sum_le_sum fun g₂ (_ : g₂ ∈ Finset.univ) => hblock g₁ g₂
  have hlhs_eq :
      (∑ g₁ : Fin n → Bool, ∑ g₂ : Fin n → Bool,
          ((((dirM4 n g₁ g₂ : ℕ) : ℝ≥0∞) / 4) * (μ (cyl n g₁) * μ (cyl n g₂)) +
            if g₁ = g₂ then directedRendezvousValue * (μ (cyl n g₁) * μ (cyl n g₂)) else 0)) =
        (∑ g₁ : Fin n → Bool, ∑ g₂ : Fin n → Bool,
            (((dirM4 n g₁ g₂ : ℕ) : ℝ≥0∞) / 4) * (μ (cyl n g₁) * μ (cyl n g₂))) +
          directedRendezvousValue * (∑ g : Fin n → Bool, μ (cyl n g) * μ (cyl n g)) := by
    simp_rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g₁ _ => ?_
    simp
  rw [← hlhs_eq]
  exact hsum_all

end ShiftAndCylinders

section CholeskyDuality

private lemma sum_gram_sq {K : ℕ} (L : Fin K → Fin K → ℝ) (w : Fin K → ℝ) :
    ∑ i : Fin K, ∑ j : Fin K, (∑ k : Fin K, L i k * L j k) * (w i * w j) =
      ∑ k : Fin K, (∑ i : Fin K, L i k * w i) ^ 2 := by
  have h1 : ∀ i j : Fin K,
      (∑ k : Fin K, L i k * L j k) * (w i * w j) =
        ∑ k : Fin K, (L i k * w i) * (L j k * w j) := fun i j => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [h1]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sq, Finset.sum_mul_sum]

private lemma dirM4_pos_pos (n : ℕ) (hn : 1 ≤ n) (i j : Fin (2 ^ (n - 1))) :
    dirM4 n (dirPrefixOfNat n i.1) (dirPrefixOfNat n j.1) = dirA4 n i j := by
  have hinj : dirPrefixOfNat n i.1 = dirPrefixOfNat n j.1 ↔ i = j := by
    have h := (prefixEquiv n hn).injective.eq_iff (a := Sum.inl i) (b := Sum.inl j)
    simpa [prefixEquiv] using h
  unfold dirM4 dirA4
  simp [hinj]

private lemma dirM4_neg_neg (n : ℕ) (hn : 1 ≤ n) (i j : Fin (2 ^ (n - 1))) :
    dirM4 n (dirPrefixNeg n i.1) (dirPrefixNeg n j.1) = dirA4 n i j := by
  have hinj : dirPrefixNeg n i.1 = dirPrefixNeg n j.1 ↔ i = j := by
    have h := (prefixEquiv n hn).injective.eq_iff (a := Sum.inr i) (b := Sum.inr j)
    simpa [prefixEquiv] using h
  unfold dirM4 dirA4
  simp only [hinj]
  split_ifs with h
  · rfl
  · rw [show dirPrefixNeg n i.1 = fun k => !(dirPrefixOfNat n i.1 k) from rfl,
      show dirPrefixNeg n j.1 = fun k => !(dirPrefixOfNat n j.1 k) from rfl,
      dirHalfNat_neg_neg, dirHalfNat_neg_neg, add_comm]

private lemma dirM4_pos_neg (n : ℕ) (hn : 1 ≤ n) (i j : Fin (2 ^ (n - 1))) :
    dirM4 n (dirPrefixOfNat n i.1) (dirPrefixNeg n j.1) = dirC4 n i j := by
  have hne : dirPrefixOfNat n i.1 ≠ dirPrefixNeg n j.1 := by
    intro h
    have h0 := congrFun h ⟨0, hn⟩
    simp [dirPrefixOfNat, dirPrefixNeg] at h0
  unfold dirM4 dirC4
  simp [hne]

private lemma dirM4_neg_pos (n : ℕ) (hn : 1 ≤ n) (i j : Fin (2 ^ (n - 1))) :
    dirM4 n (dirPrefixNeg n i.1) (dirPrefixOfNat n j.1) = dirC4 n i j := by
  have hne : dirPrefixNeg n i.1 ≠ dirPrefixOfNat n j.1 := by
    intro h
    have h0 := congrFun h ⟨0, hn⟩
    simp [dirPrefixOfNat, dirPrefixNeg] at h0
  unfold dirM4 dirC4
  simp only [hne, ↓reduceIte]
  have h1 : dirHalfNat n (dirPrefixNeg n i.1) (dirPrefixOfNat n j.1) =
      dirHalfNat n (dirPrefixNeg n j.1) (dirPrefixOfNat n i.1) := by
    have hneg_j : dirPrefixOfNat n j.1 = fun k => !(dirPrefixNeg n j.1 k) := by
      funext k; simp [dirPrefixNeg]
    conv_lhs =>
      rw [show dirPrefixNeg n i.1 = fun k => !(dirPrefixOfNat n i.1 k) from rfl, hneg_j]
    exact dirHalfNat_neg_neg n (dirPrefixOfNat n i.1) (dirPrefixNeg n j.1)
  have h2 : dirHalfNat n (dirPrefixOfNat n j.1) (dirPrefixNeg n i.1) =
      dirHalfNat n (dirPrefixOfNat n i.1) (dirPrefixNeg n j.1) := by
    have hneg_j : dirPrefixOfNat n j.1 = fun k => !(dirPrefixNeg n j.1 k) := by
      funext k; simp [dirPrefixNeg]
    conv_lhs =>
      rw [hneg_j, show dirPrefixNeg n i.1 = fun k => !(dirPrefixOfNat n i.1 k) from rfl]
    exact dirHalfNat_neg_neg n (dirPrefixNeg n j.1) (dirPrefixOfNat n i.1)
  rw [h1, h2, add_comm]

private lemma dirM4_quad_eq_blocks (n : ℕ) (hn : 1 ≤ n) (x : (Fin n → Bool) → ℝ) :
    (∑ g₁ : Fin n → Bool, ∑ g₂ : Fin n → Bool, (dirM4 n g₁ g₂ : ℝ) * (x g₁ * x g₂)) =
      (∑ i : Fin (2 ^ (n - 1)), ∑ j : Fin (2 ^ (n - 1)),
        (dirA4 n i j : ℝ) *
          (x (dirPrefixOfNat n i.1) * x (dirPrefixOfNat n j.1) +
           x (dirPrefixNeg n i.1) * x (dirPrefixNeg n j.1))) +
      (∑ i : Fin (2 ^ (n - 1)), ∑ j : Fin (2 ^ (n - 1)),
        (dirC4 n i j : ℝ) *
          (x (dirPrefixOfNat n i.1) * x (dirPrefixNeg n j.1) +
           x (dirPrefixNeg n i.1) * x (dirPrefixOfNat n j.1))) := by
  let e := prefixEquiv n hn
  rw [← e.sum_comp]
  simp_rw [← e.sum_comp]
  rw [Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type]
  have he_inl : ∀ i, e (Sum.inl i) = dirPrefixOfNat n i.1 := fun _ => rfl
  have he_inr : ∀ i, e (Sum.inr i) = dirPrefixNeg n i.1 := fun _ => rfl
  simp_rw [he_inl, he_inr, dirM4_pos_pos n hn, dirM4_neg_neg n hn,
    dirM4_pos_neg n hn, dirM4_neg_pos n hn, Finset.sum_add_distrib]
  have hA :
      (∑ i : Fin (2 ^ (n - 1)), ∑ j : Fin (2 ^ (n - 1)),
        (dirA4 n i j : ℝ) *
          (x (dirPrefixOfNat n i.1) * x (dirPrefixOfNat n j.1) +
           x (dirPrefixNeg n i.1) * x (dirPrefixNeg n j.1))) =
      (∑ i : Fin (2 ^ (n - 1)), ∑ j : Fin (2 ^ (n - 1)),
        (dirA4 n i j : ℝ) * (x (dirPrefixOfNat n i.1) * x (dirPrefixOfNat n j.1))) +
      (∑ i : Fin (2 ^ (n - 1)), ∑ j : Fin (2 ^ (n - 1)),
        (dirA4 n i j : ℝ) * (x (dirPrefixNeg n i.1) * x (dirPrefixNeg n j.1))) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  have hC :
      (∑ i : Fin (2 ^ (n - 1)), ∑ j : Fin (2 ^ (n - 1)),
        (dirC4 n i j : ℝ) *
          (x (dirPrefixOfNat n i.1) * x (dirPrefixNeg n j.1) +
           x (dirPrefixNeg n i.1) * x (dirPrefixOfNat n j.1))) =
      (∑ i : Fin (2 ^ (n - 1)), ∑ j : Fin (2 ^ (n - 1)),
        (dirC4 n i j : ℝ) * (x (dirPrefixOfNat n i.1) * x (dirPrefixNeg n j.1))) +
      (∑ i : Fin (2 ^ (n - 1)), ∑ j : Fin (2 ^ (n - 1)),
        (dirC4 n i j : ℝ) * (x (dirPrefixNeg n i.1) * x (dirPrefixOfNat n j.1))) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hA, hC]
  ring

private lemma cholesky_quad_lower
    (n : ℕ) (p q B : ℕ) (hq : 0 < q) (hB : 0 < B)
    (Lp Lm : Fin (2 ^ (n - 1)) → Fin (2 ^ (n - 1)) → ℤ)
    (hA : ∀ i j : Fin (2 ^ (n - 1)),
      2 * (q : ℤ) * (∑ k : Fin (2 ^ (n - 1)), Lp i k * Lp j k +
                     ∑ k : Fin (2 ^ (n - 1)), Lm i k * Lm j k) ≤
      (B : ℤ) ^ 2 * ((q : ℤ) * (dirA4 n i j : ℤ) - if i = j then 0 else 4 * (p : ℤ)))
    (hC : ∀ i j : Fin (2 ^ (n - 1)),
      2 * (q : ℤ) * (∑ k : Fin (2 ^ (n - 1)), Lp i k * Lp j k -
                     ∑ k : Fin (2 ^ (n - 1)), Lm i k * Lm j k) ≤
      (B : ℤ) ^ 2 * ((q : ℤ) * (dirC4 n i j : ℤ) - 4 * (p : ℤ)))
    (u v : Fin (2 ^ (n - 1)) → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hsum : ∑ i, u i + ∑ i, v i = 1) :
    ((p : ℝ) / (q : ℝ)) * (1 - ∑ i, (u i ^ 2 + v i ^ 2)) ≤
      (1 / 4 : ℝ) *
        ((∑ i, ∑ j, (dirA4 n i j : ℝ) * (u i * u j + v i * v j)) +
         (∑ i, ∑ j, (dirC4 n i j : ℝ) * (u i * v j + v i * u j))) := by
  let K := 2 ^ (n - 1)
  have hA_r : ∀ i j : Fin K,
      2 * (q : ℝ) * ((∑ k : Fin K, (Lp i k : ℝ) * (Lp j k : ℝ)) +
                     (∑ k : Fin K, (Lm i k : ℝ) * (Lm j k : ℝ))) ≤
      (B : ℝ) ^ 2 * ((q : ℝ) * (dirA4 n i j : ℝ) - if i = j then 0 else 4 * (p : ℝ)) := by
    intro i j
    have h := hA i j
    split_ifs at h ⊢
    · exact_mod_cast h
    · exact_mod_cast h
  have hC_r : ∀ i j : Fin K,
      2 * (q : ℝ) * ((∑ k : Fin K, (Lp i k : ℝ) * (Lp j k : ℝ)) -
                     (∑ k : Fin K, (Lm i k : ℝ) * (Lm j k : ℝ))) ≤
      (B : ℝ) ^ 2 * ((q : ℝ) * (dirC4 n i j : ℝ) - 4 * (p : ℝ)) := by
    intro i j
    exact_mod_cast hC i j
  have hpair : ∀ i j : Fin K,
      2 * (q : ℝ) *
        ((∑ k : Fin K, (Lp i k : ℝ) * (Lp j k : ℝ)) * ((u i + v i) * (u j + v j)) +
         (∑ k : Fin K, (Lm i k : ℝ) * (Lm j k : ℝ)) * ((u i - v i) * (u j - v j))) ≤
      (B : ℝ) ^ 2 *
        ((q : ℝ) * ((dirA4 n i j : ℝ) * (u i * u j + v i * v j) +
                    (dirC4 n i j : ℝ) * (u i * v j + v i * u j)) -
         4 * (p : ℝ) * ((u i + v i) * (u j + v j) - if i = j then u i * u j + v i * v j else 0)) := by
    intro i j
    have h1 := mul_le_mul_of_nonneg_right (hA_r i j)
      (show 0 ≤ u i * u j + v i * v j by
        exact add_nonneg (mul_nonneg (hu i) (hu j)) (mul_nonneg (hv i) (hv j)))
    have h2 := mul_le_mul_of_nonneg_right (hC_r i j)
      (show 0 ≤ u i * v j + v i * u j by
        exact add_nonneg (mul_nonneg (hu i) (hv j)) (mul_nonneg (hv i) (hu j)))
    have hadd := add_le_add h1 h2
    have hlhs :
        2 * (q : ℝ) * ((∑ k : Fin K, (Lp i k : ℝ) * (Lp j k : ℝ)) +
                       (∑ k : Fin K, (Lm i k : ℝ) * (Lm j k : ℝ))) * (u i * u j + v i * v j) +
        2 * (q : ℝ) * ((∑ k : Fin K, (Lp i k : ℝ) * (Lp j k : ℝ)) -
                       (∑ k : Fin K, (Lm i k : ℝ) * (Lm j k : ℝ))) * (u i * v j + v i * u j) =
        2 * (q : ℝ) *
          ((∑ k : Fin K, (Lp i k : ℝ) * (Lp j k : ℝ)) * ((u i + v i) * (u j + v j)) +
           (∑ k : Fin K, (Lm i k : ℝ) * (Lm j k : ℝ)) * ((u i - v i) * (u j - v j))) := by
      ring
    have hrhs :
        (B : ℝ) ^ 2 * ((q : ℝ) * (dirA4 n i j : ℝ) - if i = j then 0 else 4 * (p : ℝ)) *
          (u i * u j + v i * v j) +
        (B : ℝ) ^ 2 * ((q : ℝ) * (dirC4 n i j : ℝ) - 4 * (p : ℝ)) *
          (u i * v j + v i * u j) =
        (B : ℝ) ^ 2 *
          ((q : ℝ) * ((dirA4 n i j : ℝ) * (u i * u j + v i * v j) +
                      (dirC4 n i j : ℝ) * (u i * v j + v i * u j)) -
           4 * (p : ℝ) *
             ((u i + v i) * (u j + v j) - if i = j then u i * u j + v i * v j else 0)) := by
      split_ifs <;> ring
    linarith
  have hsum_ineq := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpair i j
  have hlhs_nonneg :
      0 ≤ ∑ i : Fin K, ∑ j : Fin K,
        2 * (q : ℝ) *
          ((∑ k : Fin K, (Lp i k : ℝ) * (Lp j k : ℝ)) * ((u i + v i) * (u j + v j)) +
           (∑ k : Fin K, (Lm i k : ℝ) * (Lm j k : ℝ)) * ((u i - v i) * (u j - v j))) := by
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [sum_gram_sq (fun i k => (Lp i k : ℝ)) (fun i => u i + v i),
      sum_gram_sq (fun i k => (Lm i k : ℝ)) (fun i => u i - v i)]
    positivity
  have hsum_uv_sq :
      ∑ i : Fin K, ∑ j : Fin K, (u i + v i) * (u j + v j) = 1 := by
    rw [← Finset.sum_mul_sum, Finset.sum_add_distrib, hsum, one_mul]
  have hsum_diag :
      ∑ i : Fin K, ∑ j : Fin K, (if i = j then u i * u j + v i * v j else 0) =
        ∑ i : Fin K, (u i ^ 2 + v i ^ 2) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sq]
  have hrhs_eq :
      (∑ i : Fin K, ∑ j : Fin K,
        (B : ℝ) ^ 2 *
          ((q : ℝ) * ((dirA4 n i j : ℝ) * (u i * u j + v i * v j) +
                      (dirC4 n i j : ℝ) * (u i * v j + v i * u j)) -
           4 * (p : ℝ) *
             ((u i + v i) * (u j + v j) - if i = j then u i * u j + v i * v j else 0))) =
      (B : ℝ) ^ 2 *
        ((q : ℝ) *
            ((∑ i : Fin K, ∑ j : Fin K, (dirA4 n i j : ℝ) * (u i * u j + v i * v j)) +
             (∑ i : Fin K, ∑ j : Fin K, (dirC4 n i j : ℝ) * (u i * v j + v i * u j))) -
          4 * (p : ℝ) * (1 - ∑ i : Fin K, (u i ^ 2 + v i ^ 2))) := by
    simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsum_uv_sq, hsum_diag, Finset.sum_add_distrib]
  have hmain : 0 ≤ (B : ℝ) ^ 2 *
      ((q : ℝ) *
          ((∑ i : Fin K, ∑ j : Fin K, (dirA4 n i j : ℝ) * (u i * u j + v i * v j)) +
           (∑ i : Fin K, ∑ j : Fin K, (dirC4 n i j : ℝ) * (u i * v j + v i * u j))) -
        4 * (p : ℝ) * (1 - ∑ i : Fin K, (u i ^ 2 + v i ^ 2))) := by
    rw [← hrhs_eq]
    exact le_trans hlhs_nonneg hsum_ineq
  have hB2_pos : (0 : ℝ) < (B : ℝ) ^ 2 := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hinner :
      0 ≤ (q : ℝ) *
          ((∑ i : Fin K, ∑ j : Fin K, (dirA4 n i j : ℝ) * (u i * u j + v i * v j)) +
           (∑ i : Fin K, ∑ j : Fin K, (dirC4 n i j : ℝ) * (u i * v j + v i * u j))) -
        4 * (p : ℝ) * (1 - ∑ i : Fin K, (u i ^ 2 + v i ^ 2)) :=
    nonneg_of_mul_nonneg_right hmain hB2_pos
  have hdiv :
      (p : ℝ) / (q : ℝ) * (1 - ∑ i : Fin K, (u i ^ 2 + v i ^ 2)) * (4 * (q : ℝ)) ≤
        (1 / 4 : ℝ) *
          ((∑ i : Fin K, ∑ j : Fin K, (dirA4 n i j : ℝ) * (u i * u j + v i * v j)) +
           (∑ i : Fin K, ∑ j : Fin K, (dirC4 n i j : ℝ) * (u i * v j + v i * u j))) *
          (4 * (q : ℝ)) := by
    have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    have h1 : (p : ℝ) / (q : ℝ) * (1 - ∑ i : Fin K, (u i ^ 2 + v i ^ 2)) * (4 * (q : ℝ)) =
        4 * (p : ℝ) * (1 - ∑ i : Fin K, (u i ^ 2 + v i ^ 2)) := by
      field_simp [hq_ne]
    have h2 :
        (1 / 4 : ℝ) *
          ((∑ i : Fin K, ∑ j : Fin K, (dirA4 n i j : ℝ) * (u i * u j + v i * v j)) +
           (∑ i : Fin K, ∑ j : Fin K, (dirC4 n i j : ℝ) * (u i * v j + v i * u j))) *
          (4 * (q : ℝ)) =
        (q : ℝ) *
          ((∑ i : Fin K, ∑ j : Fin K, (dirA4 n i j : ℝ) * (u i * u j + v i * v j)) +
           (∑ i : Fin K, ∑ j : Fin K, (dirC4 n i j : ℝ) * (u i * v j + v i * u j))) := by
      ring
    linarith
  exact le_of_mul_le_mul_right hdiv (show (0 : ℝ) < 4 * (q : ℝ) by positivity)

/-- Master bridge theorem: a Z₂-symmetric integer Cholesky certificate for the finite-horizon
matrices `dirA4 n` and `dirC4 n` proves `ENNReal.ofReal (p / q) ≤ directedRendezvousValue`
without assuming existence of an optimal strategy. -/
theorem directedRendezvousValue_ge_of_cholesky_blocks
    (n : ℕ) (hn : 1 ≤ n) (p q B : ℕ) (hq : 0 < q) (hB : 0 < B)
    (hfp : (p : ℝ) < (n : ℝ) * (q : ℝ))
    (Lp Lm : Fin (2 ^ (n - 1)) → Fin (2 ^ (n - 1)) → ℤ)
    (hA : ∀ i j : Fin (2 ^ (n - 1)),
      2 * (q : ℤ) * (∑ k : Fin (2 ^ (n - 1)), Lp i k * Lp j k +
                     ∑ k : Fin (2 ^ (n - 1)), Lm i k * Lm j k) ≤
      (B : ℤ) ^ 2 * ((q : ℤ) * (dirA4 n i j : ℤ) - if i = j then 0 else 4 * (p : ℤ)))
    (hC : ∀ i j : Fin (2 ^ (n - 1)),
      2 * (q : ℤ) * (∑ k : Fin (2 ^ (n - 1)), Lp i k * Lp j k -
                     ∑ k : Fin (2 ^ (n - 1)), Lm i k * Lm j k) ≤
      (B : ℤ) ^ 2 * ((q : ℤ) * (dirC4 n i j : ℤ) - 4 * (p : ℤ))) :
    ENNReal.ofReal ((p : ℝ) / (q : ℝ)) ≤ directedRendezvousValue := by
  by_contra hnot
  have hlt : directedRendezvousValue < ENNReal.ofReal ((p : ℝ) / (q : ℝ)) := lt_of_not_ge hnot
  have hR_ne_top : directedRendezvousValue ≠ ⊤ := ne_top_of_lt hlt
  set R : ℝ := directedRendezvousValue.toReal
  have hR_nonneg : 0 ≤ R := ENNReal.toReal_nonneg
  have hR_eq : ENNReal.ofReal R = directedRendezvousValue := ENNReal.ofReal_toReal hR_ne_top
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hpq_nonneg : 0 ≤ (p : ℝ) / (q : ℝ) := by positivity
  have hR_lt_pq : R < (p : ℝ) / (q : ℝ) := by
    have hto := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
    rwa [ENNReal.toReal_ofReal hpq_nonneg] at hto
  have hpq_lt_n : (p : ℝ) / (q : ℝ) < (n : ℝ) := (div_lt_iff₀ hq_pos).mpr hfp
  set ε : ℝ := min (((p : ℝ) / (q : ℝ) - R) / 2) (((n : ℝ) - (p : ℝ) / (q : ℝ)) / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hgrid_lb : ∀ (μ : Measure GridSeq) (_ : IsProbabilityMeasure μ),
      ENNReal.ofReal (R + ε) ≤
        dirExpectedTime
          ⟨μ.map gridToPure, inferInstance⟩ := by
    intro μ hμ
    have hfh := dirExpectedTime_gridMap_ge_finiteHorizon n μ
    let x : (Fin n → Bool) → ℝ := fun g => (μ (cyl n g)).toReal
    have hx_nn : ∀ g, 0 ≤ x g := fun _ => ENNReal.toReal_nonneg
    have hx_ofReal : ∀ g, ENNReal.ofReal (x g) = μ (cyl n g) := fun g =>
      ENNReal.ofReal_toReal (measure_ne_top μ (cyl n g))
    have hsum_cyl_enn : ∑ g : Fin n → Bool, μ (cyl n g) = 1 := by
      rw [← measure_biUnion_finset (cyl_pairwiseDisjoint n) (fun g _ => measurableSet_cyl n g),
        biUnion_cyl n, measure_univ]
    have hx_sum : ∑ g : Fin n → Bool, x g = 1 := by
      have h1 : ENNReal.ofReal (∑ g : Fin n → Bool, x g) = 1 := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun g _ => hx_nn g)]
        simp_rw [hx_ofReal]
        exact hsum_cyl_enn
      have h2 := congrArg ENNReal.toReal h1
      rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun g _ => hx_nn g), ENNReal.toReal_one] at h2
      exact h2
    set Q : ℝ :=
      (1 / 4 : ℝ) * ∑ g₁ : Fin n → Bool, ∑ g₂ : Fin n → Bool, (dirM4 n g₁ g₂ : ℝ) * (x g₁ * x g₂)
    set S₂ : ℝ := ∑ g : Fin n → Bool, x g ^ 2
    have hQ_nn : 0 ≤ Q := by
      dsimp [Q]
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun g₁ _ => Finset.sum_nonneg fun g₂ _ => ?_)
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hx_nn g₁) (hx_nn g₂))
    have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun g _ => sq_nonneg (x g)
    have hS₂_le_one : S₂ ≤ 1 := by
      rw [← hx_sum]
      refine Finset.sum_le_sum fun g _ => ?_
      have hle1 : x g ≤ 1 := by
        rw [← hx_sum]
        exact Finset.single_le_sum (fun g' _ => hx_nn g') (Finset.mem_univ g)
      nlinarith [hx_nn g]
    have hQ_enn :
        ENNReal.ofReal Q =
          ∑ g₁ : Fin n → Bool, ∑ g₂ : Fin n → Bool,
            (((dirM4 n g₁ g₂ : ℕ) : ℝ≥0∞) / 4) * (μ (cyl n g₁) * μ (cyl n g₂)) := by
      have hQ_rw :
          Q = ∑ g₁ : Fin n → Bool, ∑ g₂ : Fin n → Bool,
            (((dirM4 n g₁ g₂ : ℕ) : ℝ) / 4) * (x g₁ * x g₂) := by
        dsimp [Q]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g₂ _ => by ring
      rw [hQ_rw, ENNReal.ofReal_sum_of_nonneg (fun g₁ _ => Finset.sum_nonneg fun g₂ _ =>
        mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (mul_nonneg (hx_nn g₁) (hx_nn g₂)))]
      refine Finset.sum_congr rfl fun g₁ _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun g₂ _ =>
        mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (mul_nonneg (hx_nn g₁) (hx_nn g₂)))]
      refine Finset.sum_congr rfl fun g₂ _ => ?_
      rw [ENNReal.ofReal_mul (div_nonneg (Nat.cast_nonneg _) (by norm_num)),
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4), ENNReal.ofReal_natCast,
        ENNReal.ofReal_ofNat, ENNReal.ofReal_mul (hx_nn g₁), hx_ofReal, hx_ofReal]
    have hS₂_enn :
        ENNReal.ofReal S₂ = ∑ g : Fin n → Bool, μ (cyl n g) * μ (cyl n g) := by
      dsimp [S₂]
      rw [ENNReal.ofReal_sum_of_nonneg (fun g _ => sq_nonneg (x g))]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [sq, ENNReal.ofReal_mul (hx_nn g), hx_ofReal]
    have hdiag_lb : (n : ℝ) * S₂ ≤ Q := by
      have h1 :
          ∑ g : Fin n → Bool, (dirM4 n g g : ℝ) * (x g * x g) ≤
            ∑ g₁ : Fin n → Bool, ∑ g₂ : Fin n → Bool, (dirM4 n g₁ g₂ : ℝ) * (x g₁ * x g₂) := by
        refine Finset.sum_le_sum fun g₁ _ => ?_
        exact Finset.single_le_sum
          (fun g₂ _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hx_nn g₁) (hx_nn g₂)))
          (Finset.mem_univ g₁)
      have h2 : ∑ g : Fin n → Bool, (dirM4 n g g : ℝ) * (x g * x g) = 4 * (n : ℝ) * S₂ := by
        dsimp [S₂]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        simp [dirM4, sq]
      dsimp [Q]
      linarith
    have hchol_lb : ((p : ℝ) / (q : ℝ)) * (1 - S₂) ≤ Q := by
      let u : Fin (2 ^ (n - 1)) → ℝ := fun i => x (dirPrefixOfNat n i.1)
      let v : Fin (2 ^ (n - 1)) → ℝ := fun i => x (dirPrefixNeg n i.1)
      have huv_sum : ∑ i, u i + ∑ i, v i = 1 := by
        have h := (prefixEquiv n hn).sum_comp x
        rw [Fintype.sum_sum_type] at h
        simpa [u, v, prefixEquiv, hx_sum] using h
      have hS₂_eq : S₂ = ∑ i, (u i ^ 2 + v i ^ 2) := by
        have h := (prefixEquiv n hn).sum_comp (fun g => x g ^ 2)
        rw [Fintype.sum_sum_type] at h
        dsimp [S₂]
        rw [← h, Finset.sum_add_distrib]
        rfl
      have hQ_blocks :
          Q = (1 / 4 : ℝ) *
            ((∑ i, ∑ j, (dirA4 n i j : ℝ) * (u i * u j + v i * v j)) +
             (∑ i, ∑ j, (dirC4 n i j : ℝ) * (u i * v j + v i * u j))) := by
        dsimp [Q, u, v]
        rw [dirM4_quad_eq_blocks n hn x]
      rw [hS₂_eq, hQ_blocks]
      exact cholesky_quad_lower n p q B hq hB Lp Lm hA hC u v
        (fun i => hx_nn _) (fun i => hx_nn _) huv_sum
    have hreal_lb : R + ε ≤ Q + R * S₂ := by
      by_cases hcase : (1 / 2 : ℝ) ≤ 1 - S₂
      · have hε1 : ε ≤ ((p : ℝ) / (q : ℝ) - R) / 2 := min_le_left _ _
        nlinarith
      · push Not at hcase
        have hε2 : ε ≤ ((n : ℝ) - (p : ℝ) / (q : ℝ)) / 2 := min_le_right _ _
        nlinarith
    calc ENNReal.ofReal (R + ε)
        ≤ ENNReal.ofReal (Q + R * S₂) := ENNReal.ofReal_le_ofReal hreal_lb
      _ = ENNReal.ofReal Q + ENNReal.ofReal R * ENNReal.ofReal S₂ := by
          rw [ENNReal.ofReal_add hQ_nn (mul_nonneg hR_nonneg hS₂_nn),
            ENNReal.ofReal_mul hR_nonneg]
      _ = (∑ g₁ : Fin n → Bool, ∑ g₂ : Fin n → Bool,
            (((dirM4 n g₁ g₂ : ℕ) : ℝ≥0∞) / 4) * (μ (cyl n g₁) * μ (cyl n g₂))) +
          directedRendezvousValue * (∑ g : Fin n → Bool, μ (cyl n g) * μ (cyl n g)) := by
          rw [hQ_enn, hR_eq, hS₂_enn]
      _ ≤ dirExpectedTime
            ⟨μ.map gridToPure, inferInstance⟩ :=
          hfh
  have hle_R : ENNReal.ofReal (R + ε) ≤ ENNReal.ofReal R := by
    rw [hR_eq, directedRendezvousValue_eq_gridInf]
    exact le_iInf fun μ => le_iInf fun hμ => hgrid_lb μ hμ
  have hcontra : R + ε ≤ R := (ENNReal.ofReal_le_ofReal_iff hR_nonneg).mp hle_R
  linarith

/-- Corollary: the same Z₂-symmetric Cholesky certificate lower-bounds Alpern's undirected
symmetric rendezvous value `R^s`. -/
theorem symmetricRendezvousValue_ge_of_cholesky_blocks
    (n : ℕ) (hn : 1 ≤ n) (p q B : ℕ) (hq : 0 < q) (hB : 0 < B)
    (hfp : (p : ℝ) < (n : ℝ) * (q : ℝ))
    (Lp Lm : Fin (2 ^ (n - 1)) → Fin (2 ^ (n - 1)) → ℤ)
    (hA : ∀ i j : Fin (2 ^ (n - 1)),
      2 * (q : ℤ) * (∑ k : Fin (2 ^ (n - 1)), Lp i k * Lp j k +
                     ∑ k : Fin (2 ^ (n - 1)), Lm i k * Lm j k) ≤
      (B : ℤ) ^ 2 * ((q : ℤ) * (dirA4 n i j : ℤ) - if i = j then 0 else 4 * (p : ℤ)))
    (hC : ∀ i j : Fin (2 ^ (n - 1)),
      2 * (q : ℤ) * (∑ k : Fin (2 ^ (n - 1)), Lp i k * Lp j k -
                     ∑ k : Fin (2 ^ (n - 1)), Lm i k * Lm j k) ≤
      (B : ℤ) ^ 2 * ((q : ℤ) * (dirC4 n i j : ℤ) - 4 * (p : ℤ))) :
    ENNReal.ofReal ((p : ℝ) / (q : ℝ)) ≤ symmetricRendezvousValue :=
  le_trans
    (directedRendezvousValue_ge_of_cholesky_blocks n hn p q B hq hB hfp Lp Lm hA hC)
    directedRendezvousValue_le_symmetricRendezvousValue

end CholeskyDuality

end AlpernRendezvous
