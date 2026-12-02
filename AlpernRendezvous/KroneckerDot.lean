module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import AlpernRendezvous.Defs
public import AlpernRendezvous.LowerCertData

/-!
# Kernel-Checked Kronecker Dot Product and Directed-Line Cholesky Certificate Soundness

This file proves the soundness infrastructure for the pure-kernel `n = 9` (`K = 256`,
`f = 4199 / 1000`, `B = 100000`) exact integer Cholesky lower-bound certificate:

* `kronecker_dot_eq`: universal Kronecker substitution theorem showing that for any `K ≥ 1`,
  `U, R` with `K * U * U < R`, and `a, b : Fin K → ℕ` bounded by `U`,
  `((∑ k, a k * R ^ k) * (∑ k, b k * R ^ (K - 1 - k)) / R ^ (K - 1)) % R = ∑ k, a k * b k`.
* `unpackRow_spec`: soundness of the compact 20-bit Horner row unpacker into 49-bit Kronecker
  polynomials `(fullP, fullQ, fullS)`.
* `dirHalf_trajOf_eq`, `dirHalf_negTrajOf_eq`: equivalence between the fast shifted-`List ℕ`
  path evaluator and `Defs.dirHalfNat`, `Defs.dirA4`, `Defs.dirC4`.
* `dirA4_symm`, `dirC4_symm`: symmetry of the finite-horizon directed-line matrices.
* `checkPair_sound`, `checkRangeGo_indexedRows_sound`: soundness of the pure-`ℕ`
  upper-triangular pair checker for both matrix inequalities `A` and `C`.
-/

set_option autoImplicit false

@[expose] public section

namespace AlpernRendezvous

private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

private lemma nat_beq_eq_true (a b : ℕ) : Nat.beq a b = true ↔ a = b := by
  rw [Nat.beq_eq]

private lemma nat_beq_eq_false (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, nat_beq_eq_true]

private lemma nat_ble_eq_false (a b : ℕ) : Nat.ble a b = false ↔ ¬ a ≤ b := by
  rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]

/-! ## Universal Kronecker Dot-Product Soundness -/

private lemma sum_range_mul_pow_lt {R : ℕ} (m : ℕ) (c : ℕ → ℕ) (hc : ∀ e < m, c e < R) :
    ∑ e ∈ Finset.range m, c e * R ^ e < R ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hprev : ∑ e ∈ Finset.range m, c e * R ^ e < R ^ m :=
      ih (fun e he => hc e (Nat.lt_succ_of_lt he))
    have hcm : c m + 1 ≤ R := hc m (Nat.lt_succ_self m)
    calc (∑ e ∈ Finset.range m, c e * R ^ e) + c m * R ^ m
        < R ^ m + c m * R ^ m := Nat.add_lt_add_right hprev _
      _ = (c m + 1) * R ^ m := by ring
      _ ≤ R * R ^ m := Nat.mul_le_mul_right _ hcm

/-- Universal Kronecker `Nat.mul` / `Nat.div` / `Nat.mod` dot-product theorem:
packing `a` ascending and `b` descending in radix `R > K * U^2` recovers `∑ k, a k * b k`
at slot `K - 1` without carry interference from lower or upper cross terms. -/
theorem kronecker_dot_eq {K U R : ℕ} (hK : 1 ≤ K) (hR : K * U * U < R)
    (a b : Fin K → ℕ) (ha : ∀ k, a k < U) (hb : ∀ k, b k < U) :
    ((∑ k : Fin K, a k * R ^ k.1) * (∑ k : Fin K, b k * R ^ (K - 1 - k.1)) / R ^ (K - 1)) % R =
      ∑ k : Fin K, a k * b k := by
  have hR_pos : 0 < R := lt_of_le_of_lt (Nat.zero_le _) hR
  have hpow_pos : 0 < R ^ (K - 1) := pow_pos hR_pos _
  let f : Fin K × Fin K → ℕ := fun p => (a p.1 * b p.2) * R ^ (p.1.1 + (K - 1 - p.2.1))
  have hexpand :
      (∑ k : Fin K, a k * R ^ k.1) * (∑ k : Fin K, b k * R ^ (K - 1 - k.1)) =
        ∑ p : Fin K × Fin K, f p := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp [f]
    rw [pow_add]
    ring
  let sLow : Finset (Fin K × Fin K) := Finset.univ.filter (fun p => p.1.1 < p.2.1)
  let sDiag : Finset (Fin K × Fin K) := Finset.univ.filter (fun p => p.1.1 = p.2.1)
  let sHigh : Finset (Fin K × Fin K) := Finset.univ.filter (fun p => p.2.1 < p.1.1)
  have hpart : ∑ p : Fin K × Fin K, f p =
      (∑ p ∈ sLow, f p) + (∑ p ∈ sDiag, f p) + (∑ p ∈ sHigh, f p) := by
    have hdisj1 : Disjoint sLow sDiag := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [sLow, sDiag, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      omega
    have hdisj2 : Disjoint (sLow ∪ sDiag) sHigh := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [sLow, sDiag, sHigh, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp1 hp2
      omega
    have hunion : sLow ∪ sDiag ∪ sHigh = Finset.univ := by
      ext p
      simp only [sLow, sDiag, sHigh, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      omega
    rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, hunion]
  have hdiag : ∑ p ∈ sDiag, f p = (∑ k : Fin K, a k * b k) * R ^ (K - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ h1
      simp only [sDiag, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      ext
      · exact congrArg Fin.val h1
      · have hval : p₁.1.1 = p₂.1.1 := congrArg Fin.val h1
        omega
    · intro k _
      refine ⟨(k, k), ?_, rfl⟩
      simp [sDiag]
    · intro p hp
      simp only [sDiag, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hpeq : p.1 = p.2 := Fin.ext hp
      have hexp : p.1.1 + (K - 1 - p.2.1) = K - 1 := by
        have := p.2.2
        omega
      dsimp [f]
      rw [hexp, hpeq]
  have hhigh : ∃ H : ℕ, ∑ p ∈ sHigh, f p = H * R * R ^ (K - 1) := by
    refine ⟨∑ p ∈ sHigh, (a p.1 * b p.2) * R ^ (p.1.1 - p.2.1 - 1), ?_⟩
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [sHigh, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hexp : p.1.1 + (K - 1 - p.2.1) = (p.1.1 - p.2.1 - 1) + 1 + (K - 1) := by
      have := p.1.2; have := p.2.2; omega
    dsimp [f]
    rw [hexp, pow_add, pow_add, pow_one]
    ring
  have hlow : ∑ p ∈ sLow, f p < R ^ (K - 1) := by
    let g : Fin K × Fin K → ℕ := fun p => p.1.1 + (K - 1 - p.2.1)
    let coeff : ℕ → ℕ := fun e => ∑ p ∈ sLow.filter (fun p => g p = e), a p.1 * b p.2
    have hgroup : ∑ p ∈ sLow, f p = ∑ e ∈ Finset.range (K - 1), coeff e * R ^ e := by
      have hmaps : ∀ p ∈ sLow, g p ∈ Finset.range (K - 1) := by
        intro p hp
        simp only [sLow, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [Finset.mem_range]
        dsimp [g]
        have := p.2.2
        omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp [coeff]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.mem_filter] at hp
      dsimp [f, g] at hp ⊢
      rw [hp.2]
    rw [hgroup]
    refine sum_range_mul_pow_lt (K - 1) coeff fun e he => ?_
    have hcard : (sLow.filter (fun p => g p = e)).card ≤ K := by
      have hinj : Set.InjOn Prod.fst (sLow.filter (fun p => g p = e) : Set (Fin K × Fin K)) := by
        intro p₁ hp₁ p₂ hp₂ hfst
        simp only [Finset.mem_coe, Finset.mem_filter, sLow, Finset.mem_univ, true_and] at hp₁ hp₂
        dsimp [g] at hp₁ hp₂
        have h1 : p₁.1.1 = p₂.1.1 := congrArg Fin.val hfst
        have hlt1 := p₁.2.2
        have hlt2 := p₂.2.2
        ext
        · exact h1
        · omega
      have hle := Finset.card_image_of_injOn hinj
      rw [← hle]
      exact (Finset.card_le_univ _).trans (by simp)
    have hterm : ∀ p ∈ sLow.filter (fun p => g p = e), a p.1 * b p.2 ≤ U * U := fun p _ =>
      Nat.mul_le_mul (le_of_lt (ha p.1)) (le_of_lt (hb p.2))
    calc coeff e
        ≤ ∑ _p ∈ sLow.filter (fun p => g p = e), U * U := Finset.sum_le_sum hterm
      _ = (sLow.filter (fun p => g p = e)).card * (U * U) := by simp
      _ ≤ K * (U * U) := Nat.mul_le_mul_right _ hcard
      _ = K * U * U := by ring
      _ < R := hR
  have hD_lt : ∑ k : Fin K, a k * b k < R := by
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin K)), a k * b k ≤ U * U := fun k _ =>
      Nat.mul_le_mul (le_of_lt (ha k)) (le_of_lt (hb k))
    calc ∑ k : Fin K, a k * b k
        ≤ ∑ _k : Fin K, U * U := Finset.sum_le_sum hterm
      _ = K * (U * U) := by simp
      _ = K * U * U := by ring
      _ < R := hR
  obtain ⟨H, hH⟩ := hhigh
  set D := ∑ k : Fin K, a k * b k
  set L := ∑ p ∈ sLow, f p
  rw [hexpand, hpart, hdiag, hH]
  have hcombine : L + D * R ^ (K - 1) + H * R * R ^ (K - 1) = L + (D + H * R) * R ^ (K - 1) := by
    ring
  rw [hcombine, Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hlow, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hD_lt]

/-! ## Compact Row Unpacking Soundness -/

lemma shiftDiv_eq : SHIFT_DIV = R_BASE ^ (K_DIM - 1) := rfl

lemma kronecker_param_lt : K_DIM * C_BASE * C_BASE < R_BASE := by
  norm_num [K_DIM, C_BASE, R_BASE]

lemma unpackBiased_lt (compact len k : ℕ) : unpackBiased compact len k < C_BASE := by
  unfold unpackBiased
  split_ifs
  · exact Nat.mod_lt _ (by norm_num [C_BASE])
  · norm_num [M_BIAS, C_BASE]

lemma unpackEntry_add_bias (compact len : ℕ) (k : Fin K_DIM) :
    unpackEntry compact len k + (M_BIAS : ℤ) = (unpackBiased compact len k.1 : ℤ) := by
  unfold unpackEntry unpackBiased
  split_ifs
  · simp only [Int.ofNat_eq_natCast]; omega
  · omega

lemma unpackEntry_add_bias_toNat (compact len : ℕ) (k : Fin K_DIM) :
    (unpackEntry compact len k + (M_BIAS : ℤ)).toNat = unpackBiased compact len k.1 := by
  rw [unpackEntry_add_bias, Int.toNat_natCast]

private lemma unpackExtract_spec (k cur : ℕ) (rev : List ℕ) (qAcc sAcc : ℕ) :
    let res := unpackExtract k cur rev qAcc sAcc
    res.1 = ((List.range k).map (fun j => (cur / C_BASE ^ j) % C_BASE)).reverse ++ rev ∧
    res.2.1 = qAcc * R_BASE ^ k +
      ∑ j ∈ Finset.range k, ((cur / C_BASE ^ j) % C_BASE) * R_BASE ^ (k - 1 - j) ∧
    res.2.2 = sAcc + ∑ j ∈ Finset.range k, (cur / C_BASE ^ j) % C_BASE := by
  induction k generalizing cur rev qAcc sAcc with
  | zero => simp [unpackExtract]
  | succ k ih =>
    simp only [unpackExtract, nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq]
    have hshift : ∀ j : ℕ, (cur / C_BASE) / C_BASE ^ j = cur / C_BASE ^ (j + 1) := by
      intro j
      rw [Nat.div_div_eq_div_mul, pow_succ']
    obtain ⟨h1, h2, h3⟩ := ih (cur / C_BASE) (cur % C_BASE :: rev)
      (qAcc * R_BASE + cur % C_BASE) (sAcc + cur % C_BASE)
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons,
        List.append_assoc, List.singleton_append]
      simp only [pow_zero, Nat.div_one]
      have hmap : List.map (fun j => cur / C_BASE / C_BASE ^ j % C_BASE) (List.range k) =
          List.map (fun j => cur / C_BASE ^ (j + 1) % C_BASE) (List.range k) :=
        List.map_congr_left fun j _ => by rw [hshift]
      simp only [Function.comp_def, hmap]
    · rw [h2, Finset.sum_range_succ']
      simp only [pow_zero, Nat.div_one, Nat.sub_zero]
      have hk1 : k + 1 - 1 = k := by omega
      have hsum : ∑ j ∈ Finset.range k, ((cur / C_BASE) / C_BASE ^ j % C_BASE) * R_BASE ^ (k - 1 - j) =
          ∑ j ∈ Finset.range k, (cur / C_BASE ^ (j + 1) % C_BASE) * R_BASE ^ (k + 1 - 1 - (j + 1)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hshift]
        have hexp : k + 1 - 1 - (j + 1) = k - 1 - j := by omega
        rw [hexp]
      rw [hsum, hk1, pow_succ']
      ring
    · rw [h3, Finset.sum_range_succ']
      simp only [pow_zero, Nat.div_one]
      have hsum : ∑ j ∈ Finset.range k, (cur / C_BASE) / C_BASE ^ j % C_BASE =
          ∑ j ∈ Finset.range k, cur / C_BASE ^ (j + 1) % C_BASE := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hshift]
      rw [hsum]
      ring

private lemma unpackPad_spec (m qAcc pAcc : ℕ) :
    (unpackPad m qAcc pAcc).1 = qAcc * R_BASE ^ m + ∑ j ∈ Finset.range m, M_BIAS * R_BASE ^ j ∧
    (unpackPad m qAcc pAcc).2 = pAcc * R_BASE ^ m + ∑ j ∈ Finset.range m, M_BIAS * R_BASE ^ j := by
  induction m generalizing qAcc pAcc with
  | zero => simp [unpackPad]
  | succ m ih =>
    simp only [unpackPad, nat_add_eq, nat_mul_eq]
    obtain ⟨h1, h2⟩ := ih (qAcc * R_BASE + M_BIAS) (pAcc * R_BASE + M_BIAS)
    constructor
    · rw [h1, Finset.sum_range_succ, pow_succ']; ring
    · rw [h2, Finset.sum_range_succ, pow_succ']; ring

private lemma unpackBuildP_append (pAcc : ℕ) (xs ys : List ℕ) :
    unpackBuildP pAcc (xs ++ ys) = unpackBuildP (unpackBuildP pAcc xs) ys := by
  induction xs generalizing pAcc with
  | nil => rfl
  | cons a xs ih => exact ih _

private lemma unpackBuildP_reverse_map (pAcc : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    unpackBuildP pAcc ((List.range n).map f).reverse =
      pAcc * R_BASE ^ n + ∑ j ∈ Finset.range n, f j * R_BASE ^ j := by
  induction n generalizing f pAcc with
  | zero => simp [unpackBuildP]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons,
      unpackBuildP_append]
    simp only [unpackBuildP, nat_add_eq, nat_mul_eq, Function.comp_def]
    rw [ih pAcc (fun j => f (j + 1)), Finset.sum_range_succ']
    simp only [pow_zero, mul_one]
    have hmul : (∑ j ∈ Finset.range n, f (j + 1) * R_BASE ^ j) * R_BASE =
        ∑ j ∈ Finset.range n, f (j + 1) * R_BASE ^ (j + 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ]
      ring
    calc (pAcc * R_BASE ^ n + ∑ j ∈ Finset.range n, f (j + 1) * R_BASE ^ j) * R_BASE + f 0
        = pAcc * R_BASE ^ (n + 1) + (∑ j ∈ Finset.range n, f (j + 1) * R_BASE ^ j) * R_BASE + f 0 := by
          rw [pow_succ]; ring
      _ = pAcc * R_BASE ^ (n + 1) + (∑ j ∈ Finset.range n, f (j + 1) * R_BASE ^ (j + 1)) + f 0 := by
          rw [hmul]
      _ = pAcc * R_BASE ^ (n + 1) + ((∑ j ∈ Finset.range n, f (j + 1) * R_BASE ^ (j + 1)) + f 0) := by
          ring

private lemma sum_range_split_add {m n : ℕ} (hmn : m ≤ n) (g : ℕ → ℕ) :
    ∑ k ∈ Finset.range n, g k =
      (∑ j ∈ Finset.range m, g j) + ∑ j ∈ Finset.range (n - m), g (m + j) := by
  have hn : m + (n - m) = n := Nat.add_sub_of_le hmn
  conv_lhs => rw [← hn, Finset.sum_range_add]

private lemma prod_fst_mk {α β : Type*} (a : α) (b : β) : (a, b).1 = a := rfl
private lemma prod_snd_mk {α β : Type*} (a : α) (b : β) : (a, b).2 = b := rfl

private lemma unpackRow_unfold (compact len : ℕ) :
    let res := unpackExtract len compact [] 0 0
    let pad := unpackPad (K_DIM - len) res.2.1 0
    unpackRow compact len = (unpackBuildP pad.2 res.1, pad.1, res.2.2 + (K_DIM - len) * M_BIAS) := rfl

private lemma unpackRow_fst (compact len : ℕ) :
    (unpackRow compact len).1 =
      unpackBuildP (unpackPad (K_DIM - len) (unpackExtract len compact [] 0 0).2.1 0).2
        (unpackExtract len compact [] 0 0).1 :=
  (congrArg Prod.fst (unpackRow_unfold compact len)).trans (prod_fst_mk _ _)

private lemma unpackRow_snd_fst (compact len : ℕ) :
    (unpackRow compact len).2.1 =
      (unpackPad (K_DIM - len) (unpackExtract len compact [] 0 0).2.1 0).1 :=
  (congrArg Prod.fst ((congrArg Prod.snd (unpackRow_unfold compact len)).trans (prod_snd_mk _ _))).trans
    (prod_fst_mk _ _)

private lemma unpackRow_snd_snd (compact len : ℕ) :
    (unpackRow compact len).2.2 =
      (unpackExtract len compact [] 0 0).2.2 + (K_DIM - len) * M_BIAS :=
  (congrArg Prod.snd ((congrArg Prod.snd (unpackRow_unfold compact len)).trans (prod_snd_mk _ _))).trans
    (prod_snd_mk _ _)

private lemma unpackRow_spec_P (compact len : ℕ) (hlen : len ≤ K_DIM) :
    (unpackRow compact len).1 =
      ∑ k : Fin K_DIM, unpackBiased compact len k.1 * R_BASE ^ k.1 := by
  rw [unpackRow_fst]
  have hext := unpackExtract_spec len compact [] 0 0
  have hrev : (unpackExtract len compact [] 0 0).1 =
      ((List.range len).map (fun j => (compact / C_BASE ^ j) % C_BASE)).reverse := by
    simpa using hext.1
  have hpad := unpackPad_spec (K_DIM - len) (unpackExtract len compact [] 0 0).2.1 0
  have hpPad : (unpackPad (K_DIM - len) (unpackExtract len compact [] 0 0).2.1 0).2 =
      ∑ j ∈ Finset.range (K_DIM - len), M_BIAS * R_BASE ^ j := by
    simpa using hpad.2
  rw [hrev, unpackBuildP_reverse_map, hpPad, Fin.sum_univ_eq_sum_range
    (fun j => unpackBiased compact len j * R_BASE ^ j), sum_range_split_add hlen]
  have hlow : ∑ j ∈ Finset.range len, unpackBiased compact len j * R_BASE ^ j =
      ∑ j ∈ Finset.range len, (compact / C_BASE ^ j % C_BASE) * R_BASE ^ j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp only [unpackBiased, hj, ite_true]
  have hhi : ∑ j ∈ Finset.range (K_DIM - len), unpackBiased compact len (len + j) * R_BASE ^ (len + j) =
      (∑ j ∈ Finset.range (K_DIM - len), M_BIAS * R_BASE ^ j) * R_BASE ^ len := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hnot : ¬ (len + j < len) := by omega
    simp only [unpackBiased, hnot, ite_false]
    rw [pow_add, ← mul_assoc, mul_right_comm M_BIAS]
  rw [hlow, hhi, add_comm]

private lemma unpackRow_spec_Q (compact len : ℕ) (hlen : len ≤ K_DIM) :
    (unpackRow compact len).2.1 =
      ∑ k : Fin K_DIM, unpackBiased compact len k.1 * R_BASE ^ (K_DIM - 1 - k.1) := by
  rw [unpackRow_snd_fst]
  have hext := unpackExtract_spec len compact [] 0 0
  have hq0 : (unpackExtract len compact [] 0 0).2.1 =
      ∑ j ∈ Finset.range len, ((compact / C_BASE ^ j) % C_BASE) * R_BASE ^ (len - 1 - j) := by
    simpa using hext.2.1
  have hpad := unpackPad_spec (K_DIM - len) (unpackExtract len compact [] 0 0).2.1 0
  have hfullQ : (unpackPad (K_DIM - len) (unpackExtract len compact [] 0 0).2.1 0).1 =
      (unpackExtract len compact [] 0 0).2.1 * R_BASE ^ (K_DIM - len) +
        ∑ j ∈ Finset.range (K_DIM - len), M_BIAS * R_BASE ^ j := hpad.1
  rw [hfullQ, hq0, Fin.sum_univ_eq_sum_range
    (fun j => unpackBiased compact len j * R_BASE ^ (K_DIM - 1 - j)), sum_range_split_add hlen]
  have hlow : ∑ j ∈ Finset.range len, unpackBiased compact len j * R_BASE ^ (K_DIM - 1 - j) =
      (∑ j ∈ Finset.range len, (compact / C_BASE ^ j % C_BASE) * R_BASE ^ (len - 1 - j)) *
        R_BASE ^ (K_DIM - len) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp only [unpackBiased, hj, ite_true]
    have hexp : K_DIM - 1 - j = (len - 1 - j) + (K_DIM - len) := by omega
    rw [hexp, pow_add, mul_assoc]
  have hhi : ∑ j ∈ Finset.range (K_DIM - len),
      unpackBiased compact len (len + j) * R_BASE ^ (K_DIM - 1 - (len + j)) =
      ∑ j ∈ Finset.range (K_DIM - len), M_BIAS * R_BASE ^ j := by
    refine Finset.sum_bij (fun j _ => K_DIM - 1 - (len + j)) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_range] at hj₁ hj₂
      omega
    · intro m hm
      rw [Finset.mem_range] at hm
      refine ⟨K_DIM - len - 1 - m, ?_, ?_⟩
      · rw [Finset.mem_range]; omega
      · omega
    · intro j _
      have hnot : ¬ (len + j < len) := by omega
      simp only [unpackBiased, hnot, ite_false]
  rw [hlow, hhi]

private lemma unpackRow_spec_S (compact len : ℕ) (hlen : len ≤ K_DIM) :
    (unpackRow compact len).2.2 =
      ∑ k : Fin K_DIM, unpackBiased compact len k.1 := by
  rw [unpackRow_snd_snd]
  have hext := unpackExtract_spec len compact [] 0 0
  have hs0 : (unpackExtract len compact [] 0 0).2.2 =
      ∑ j ∈ Finset.range len, (compact / C_BASE ^ j) % C_BASE := by
    simpa using hext.2.2
  rw [hs0, Fin.sum_univ_eq_sum_range (fun j => unpackBiased compact len j),
    sum_range_split_add hlen]
  have hlow : ∑ j ∈ Finset.range len, unpackBiased compact len j =
      ∑ j ∈ Finset.range len, compact / C_BASE ^ j % C_BASE := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp only [unpackBiased, hj, ite_true]
  have hhi : ∑ j ∈ Finset.range (K_DIM - len), unpackBiased compact len (len + j) =
      (K_DIM - len) * M_BIAS := by
    have : ∀ j ∈ Finset.range (K_DIM - len), unpackBiased compact len (len + j) = M_BIAS := by
      intro j _
      have hnot : ¬ (len + j < len) := by omega
      simp only [unpackBiased, hnot, ite_false]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hlow, hhi]

/-- Soundness of `unpackRow`: for `len ≤ K_DIM`, `unpackRow compact len` computes
the ascending Kronecker polynomial, descending Kronecker polynomial, and entry sum
of the biased row `k ↦ (unpackEntry compact len k + M_BIAS).toNat`. -/
theorem unpackRow_spec (compact len : ℕ) (hlen : len ≤ K_DIM) :
    (unpackRow compact len).1 = ∑ k : Fin K_DIM, (unpackEntry compact len k + (M_BIAS : ℤ)).toNat * R_BASE ^ k.1 ∧
    (unpackRow compact len).2.1 = ∑ k : Fin K_DIM, (unpackEntry compact len k + (M_BIAS : ℤ)).toNat * R_BASE ^ (K_DIM - 1 - k.1) ∧
    (unpackRow compact len).2.2 = ∑ k : Fin K_DIM, (unpackEntry compact len k + (M_BIAS : ℤ)).toNat ∧
    ∀ k : Fin K_DIM, (unpackEntry compact len k + (M_BIAS : ℤ)).toNat < C_BASE := by
  simp_rw [unpackEntry_add_bias_toNat compact len]
  exact ⟨unpackRow_spec_P compact len hlen, unpackRow_spec_Q compact len hlen,
    unpackRow_spec_S compact len hlen, fun k => unpackBiased_lt compact len k.1⟩

/-! ## Trajectory Equivalence with `Defs.dirHalfNat`, `dirA4`, `dirC4` -/

private def shiftedPosList (g : Fin 9 → Bool) (start : ℕ) (p : ℤ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    if h : start < 9 then
      let p' := p + stepInt (g ⟨start, h⟩)
      ((OFF : ℤ) + p').toNat :: shiftedPosList g (start + 1) p' k
    else []

private lemma trajGo_eq_shiftedPosList (idx k : ℕ) (hk : k ≤ 8) (p : ℤ)
    (hp : -((9 - k : ℕ) : ℤ) ≤ p ∧ p ≤ ((9 - k : ℕ) : ℤ)) (acc : List ℕ) :
    trajGo k idx ((OFF : ℤ) + p).toNat acc =
      acc.reverse ++ shiftedPosList (dirPrefixOfNat 9 idx) (9 - k) p k := by
  induction k generalizing p acc with
  | zero =>
    simp [trajGo, shiftedPosList]
  | succ k ih =>
    have hlt : 9 - (k + 1) < 9 := by omega
    have hne0 : 9 - (k + 1) ≠ 0 := by omega
    have hbit : dirPrefixOfNat 9 idx ⟨9 - (k + 1), hlt⟩ =
        Nat.beq (Nat.mod (Nat.div idx (Nat.pow 2 k)) 2) 1 := by
      unfold dirPrefixOfNat
      simp only [hne0, ite_false]
      have hexp : 9 - 1 - (9 - (k + 1)) = k := by omega
      rw [hexp]
    have hp_lo : -9 ≤ p := by omega
    have hp_hi : p ≤ 9 := by omega
    let p' := p + stepInt (dirPrefixOfNat 9 idx ⟨9 - (k + 1), hlt⟩)
    have hpos' : (if Nat.beq (Nat.mod (Nat.div idx (Nat.pow 2 k)) 2) 1 then
        Nat.add ((OFF : ℤ) + p).toNat 1 else Nat.sub ((OFF : ℤ) + p).toNat 1) =
        ((OFF : ℤ) + p').toNat := by
      dsimp [p']
      rw [hbit]
      cases Nat.beq (Nat.mod (Nat.div idx (Nat.pow 2 k)) 2) 1
      · simp [stepInt, OFF]; omega
      · simp [stepInt, OFF]; omega
    have hp'_bounds : -((9 - k : ℕ) : ℤ) ≤ p' ∧ p' ≤ ((9 - k : ℕ) : ℤ) := by
      dsimp [p']
      cases dirPrefixOfNat 9 idx ⟨9 - (k + 1), hlt⟩ <;> simp [stepInt] <;> omega
    simp only [trajGo]
    rw [hpos', ih (by omega) p' hp'_bounds (((OFF : ℤ) + p').toNat :: acc)]
    simp only [shiftedPosList, hlt, dite_true, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    have hnext : 9 - (k + 1) + 1 = 9 - k := by omega
    rw [hnext]

private lemma trajOf_eq_shiftedPosList (idx : ℕ) :
    trajOf idx = shiftedPosList (dirPrefixOfNat 9 idx) 0 0 9 := by
  unfold trajOf
  have h0 : dirPrefixOfNat 9 idx ⟨0, by decide⟩ = true := by simp [dirPrefixOfNat]
  have h12 : (12 : ℕ) = ((OFF : ℤ) + 1).toNat := by decide
  rw [h12, trajGo_eq_shiftedPosList idx 8 le_rfl 1 (by omega) [((OFF : ℤ) + 1).toNat]]
  conv_rhs => unfold shiftedPosList
  simp only [Nat.zero_lt_succ, dite_true, h0, stepInt, ite_true, zero_add, List.reverse_singleton,
    List.singleton_append]

private lemma map_sub_shiftedPosList (g : Fin 9 → Bool) (start k : ℕ) (hsk : start + k ≤ 9)
    (p : ℤ) (hp : -(start : ℤ) ≤ p ∧ p ≤ (start : ℤ)) :
    (shiftedPosList g start p k).map (fun v => Nat.sub 22 v) =
      shiftedPosList (fun i => !(g i)) start (-p) k := by
  induction k generalizing start p with
  | zero => simp [shiftedPosList]
  | succ k ih =>
    have hlt : start < 9 := by omega
    simp only [shiftedPosList, hlt, dite_true, List.map_cons]
    let p' := p + stepInt (g ⟨start, hlt⟩)
    have hneg_step : -p + stepInt (!(g ⟨start, hlt⟩)) = -p' := by
      dsimp [p']
      cases g ⟨start, hlt⟩ <;> simp [stepInt] <;> omega
    have hhead : Nat.sub 22 ((OFF : ℤ) + p').toNat = ((OFF : ℤ) + (-p + stepInt (!(g ⟨start, hlt⟩)))).toNat := by
      rw [hneg_step, nat_sub_eq]
      dsimp [p', OFF]
      cases g ⟨start, hlt⟩ <;> simp [stepInt] <;> omega
    have hp'_bounds : -((start + 1 : ℕ) : ℤ) ≤ p' ∧ p' ≤ ((start + 1 : ℕ) : ℤ) := by
      dsimp [p']
      cases g ⟨start, hlt⟩ <;> simp [stepInt] <;> omega
    rw [hhead, hneg_step, ih (start + 1) (by omega) p' hp'_bounds]

private lemma negTrajOf_eq_shiftedPosList (idx : ℕ) :
    (trajOf idx).map (fun v => Nat.sub 22 v) = shiftedPosList (dirPrefixNeg 9 idx) 0 0 9 := by
  rw [trajOf_eq_shiftedPosList, map_sub_shiftedPosList _ 0 9 (by omega) 0 (by omega)]
  rfl

private lemma dirHalfGo_shiftedPosList (g₁ g₂ : Fin 9 → Bool) (t k : ℕ) (htk : t + k = 9)
    (p₁ p₂ : ℤ) (hp₁ : -(t : ℤ) ≤ p₁ ∧ p₁ ≤ (t : ℤ)) (hp₂ : -(t : ℤ) ≤ p₂ ∧ p₂ ≤ (t : ℤ)) :
    dirHalfGo (t + 1) ((OFF : ℤ) + p₁).toNat ((OFF : ℤ) + p₂).toNat
      (shiftedPosList g₁ t p₁ k) (shiftedPosList g₂ t p₂ k) =
      dirHalfNat.go 9 g₁ g₂ t p₁ p₂ := by
  induction k generalizing t p₁ p₂ with
  | zero =>
    have ht : t = 9 := by omega
    subst ht
    simp only [shiftedPosList, dirHalfGo, nat_add_eq, nat_sub_eq]
    unfold dirHalfNat.go
    simp only [lt_irrefl, dite_false]
    simp only [OFF]
    omega
  | succ k ih =>
    have hlt : t < 9 := by omega
    simp only [shiftedPosList, hlt, dite_true, dirHalfGo, nat_add_eq, nat_mul_eq]
    unfold dirHalfNat.go
    simp only [hlt, dite_true]
    set p₁' := p₁ + stepInt (g₁ ⟨t, hlt⟩)
    set p₂' := p₂ + stepInt (g₂ ⟨t, hlt⟩)
    have hp₁' : -((t + 1 : ℕ) : ℤ) ≤ p₁' ∧ p₁' ≤ ((t + 1 : ℕ) : ℤ) := by
      dsimp [p₁']; cases g₁ ⟨t, hlt⟩ <;> simp [stepInt] <;> omega
    have hp₂' : -((t + 1 : ℕ) : ℤ) ≤ p₂' ∧ p₂' ≤ ((t + 1 : ℕ) : ℤ) := by
      dsimp [p₂']; cases g₂ ⟨t, hlt⟩ <;> simp [stepInt] <;> omega
    have hcond : Nat.beq ((OFF : ℤ) + p₁').toNat (((OFF : ℤ) + p₂').toNat + 2) =
        decide (p₁' = 2 + p₂') := by
      by_cases heq : p₁' = 2 + p₂'
      · simp only [heq, decide_true, nat_beq_eq_true, OFF]
        omega
      · simp only [heq, decide_false, nat_beq_eq_false, OFF]
        omega
    rw [hcond]
    by_cases heq : p₁' = 2 + p₂'
    · simp [heq]
    · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih (t + 1) (by omega) p₁' p₂' hp₁' hp₂'

/-- Fast shifted-list `dirHalf` on `trajOf` agrees with `Defs.dirHalfNat`. -/
theorem dirHalf_trajOf_eq (i j : ℕ) :
    dirHalf (trajOf i) (trajOf j) =
      dirHalfNat 9 (dirPrefixOfNat 9 i) (dirPrefixOfNat 9 j) := by
  unfold dirHalf dirHalfNat
  rw [trajOf_eq_shiftedPosList, trajOf_eq_shiftedPosList]
  simpa [OFF] using dirHalfGo_shiftedPosList (dirPrefixOfNat 9 i) (dirPrefixOfNat 9 j)
    0 9 rfl 0 0 (by omega) (by omega)

/-- Fast shifted-list `dirHalf` on `(negTrajOf j, trajOf i)` agrees with `Defs.dirHalfNat`. -/
theorem dirHalf_negTrajOf_eq (j i : ℕ) :
    dirHalf ((trajOf j).map (fun v => Nat.sub 22 v)) (trajOf i) =
      dirHalfNat 9 (dirPrefixNeg 9 j) (dirPrefixOfNat 9 i) := by
  unfold dirHalf dirHalfNat
  rw [negTrajOf_eq_shiftedPosList, trajOf_eq_shiftedPosList]
  simpa [OFF] using dirHalfGo_shiftedPosList (dirPrefixNeg 9 j) (dirPrefixOfNat 9 i)
    0 9 rfl 0 0 (by omega) (by omega)

/-! ## Symmetry and Step-0 Meeting Properties of `dirHalfNat`, `dirA4`, `dirC4` -/

private lemma dirHalfNat_go_neg_neg (n : ℕ) (g₁ g₂ : Fin n → Bool) (t : ℕ) (p₁ p₂ : ℤ) :
    dirHalfNat.go n (fun k => !(g₂ k)) (fun k => !(g₁ k)) t (-p₂) (-p₁) =
      dirHalfNat.go n g₁ g₂ t p₁ p₂ := by
  generalize hm : n - t = m
  induction m generalizing t p₁ p₂ with
  | zero =>
    have hnot : ¬ t < n := by omega
    unfold dirHalfNat.go
    simp only [hnot, dite_false]
    congr 1
    omega
  | succ m ih =>
    have hlt : t < n := by omega
    unfold dirHalfNat.go
    simp only [hlt, dite_true]
    have hs1 : -p₂ + stepInt (!(g₂ ⟨t, hlt⟩)) = -(p₂ + stepInt (g₂ ⟨t, hlt⟩)) := by
      cases g₂ ⟨t, hlt⟩ <;> simp [stepInt] <;> omega
    have hs2 : -p₁ + stepInt (!(g₁ ⟨t, hlt⟩)) = -(p₁ + stepInt (g₁ ⟨t, hlt⟩)) := by
      cases g₁ ⟨t, hlt⟩ <;> simp [stepInt] <;> omega
    rw [hs1, hs2]
    have hcond : (-(p₂ + stepInt (g₂ ⟨t, hlt⟩)) = 2 + -(p₁ + stepInt (g₁ ⟨t, hlt⟩))) ↔
        (p₁ + stepInt (g₁ ⟨t, hlt⟩) = 2 + (p₂ + stepInt (g₂ ⟨t, hlt⟩))) := by omega
    by_cases hmeet : p₁ + stepInt (g₁ ⟨t, hlt⟩) = 2 + (p₂ + stepInt (g₂ ⟨t, hlt⟩))
    · rw [ite_eq_left hmeet, ite_eq_left (hcond.mpr hmeet)]
    · have hmeet' : ¬ (-(p₂ + stepInt (g₂ ⟨t, hlt⟩)) = 2 + -(p₁ + stepInt (g₁ ⟨t, hlt⟩))) :=
        fun h => hmeet (hcond.mp h)
      rw [ite_eq_right hmeet, ite_eq_right hmeet']
      exact ih (t + 1) (p₁ + stepInt (g₁ ⟨t, hlt⟩)) (p₂ + stepInt (g₂ ⟨t, hlt⟩)) (by omega)

/-- Negating both paths and swapping the two players preserves `dirHalfNat`. -/
private theorem dirHalfNat_neg_neg (n : ℕ) (g₁ g₂ : Fin n → Bool) :
    dirHalfNat n (fun k => !(g₂ k)) (fun k => !(g₁ k)) = dirHalfNat n g₁ g₂ := by
  unfold dirHalfNat
  simpa using dirHalfNat_go_neg_neg n g₁ g₂ 0 0 0

/-- Opposite-starting prefixes meet at time `t = 1`, giving `dirHalfNat = 2`. -/
theorem dirHalfNat_pos_neg_eq_two {n : ℕ} (hn : 1 ≤ n) (i j : ℕ) :
    dirHalfNat n (dirPrefixOfNat n i) (dirPrefixNeg n j) = 2 := by
  unfold dirHalfNat
  unfold dirHalfNat.go
  have h0 : 0 < n := hn
  simp only [h0, dite_true]
  have h1 : dirPrefixOfNat n i ⟨0, h0⟩ = true := by simp [dirPrefixOfNat]
  have h2 : dirPrefixNeg n j ⟨0, h0⟩ = false := by simp [dirPrefixNeg, dirPrefixOfNat]
  simp [h1, h2, stepInt]

theorem dirA4_symm (n : ℕ) (i j : Fin (2 ^ (n - 1))) :
    dirA4 n i j = dirA4 n j i := by
  unfold dirA4
  by_cases h : i = j
  · subst h; rfl
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', add_comm]

theorem dirC4_symm (n : ℕ) (i j : Fin (2 ^ (n - 1))) :
    dirC4 n i j = dirC4 n j i := by
  unfold dirC4
  have hneg_inv : ∀ idx : ℕ, (fun k => !(dirPrefixNeg n idx k)) = dirPrefixOfNat n idx := by
    intro idx; funext k; simp [dirPrefixNeg]
  have h1 : dirHalfNat n (dirPrefixOfNat n j.1) (dirPrefixNeg n i.1) =
      dirHalfNat n (dirPrefixOfNat n i.1) (dirPrefixNeg n j.1) := by
    have := dirHalfNat_neg_neg n (dirPrefixOfNat n i.1) (dirPrefixNeg n j.1)
    rw [hneg_inv] at this
    exact this
  have h2 : dirHalfNat n (dirPrefixNeg n i.1) (dirPrefixOfNat n j.1) =
      dirHalfNat n (dirPrefixNeg n j.1) (dirPrefixOfNat n i.1) := by
    have := dirHalfNat_neg_neg n (dirPrefixNeg n j.1) (dirPrefixOfNat n i.1)
    rw [hneg_inv] at this
    exact this
  rw [h1, h2]

/-! ## Pair-Checker Soundness -/

private lemma signed_dot_from_biased {K : ℕ} (M : ℤ) (x y : Fin K → ℤ)
    (a b : Fin K → ℕ)
    (hx : ∀ k, x k + M = (a k : ℤ)) (hy : ∀ k, y k + M = (b k : ℤ)) :
    ∑ k : Fin K, x k * y k =
      ((∑ k : Fin K, a k * b k : ℕ) : ℤ) -
      M * (((∑ k : Fin K, a k : ℕ) + (∑ k : Fin K, b k : ℕ) : ℕ) : ℤ) +
      (K : ℤ) * M * M := by
  have hterm : ∀ k : Fin K,
      x k * y k = ((a k : ℤ) * (b k : ℤ) - M * (a k : ℤ) - M * (b k : ℤ) + M * M) := by
    intro k
    have hxk : x k = (a k : ℤ) - M := by linarith [hx k]
    have hyk : y k = (b k : ℤ) - M := by linarith [hy k]
    rw [hxk, hyk]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private lemma pair_ineq_A_of_nat (same : Bool) (gp gm sp12 sm12 a4 : ℕ)
    (h : TWO_Q * (gp + gm) + TWO_Q_2KM2 + (if same then 0 else B2_4P) ≤
         B2_Q * a4 + TWO_Q_M * (sp12 + sm12)) :
    2 * (1000 : ℤ) * (((gp : ℤ) - (M_BIAS : ℤ) * (sp12 : ℤ) + (K_DIM : ℤ) * (M_BIAS : ℤ) * (M_BIAS : ℤ)) +
                      ((gm : ℤ) - (M_BIAS : ℤ) * (sm12 : ℤ) + (K_DIM : ℤ) * (M_BIAS : ℤ) * (M_BIAS : ℤ))) ≤
    (100000 : ℤ) ^ 2 * ((1000 : ℤ) * (a4 : ℤ) - if same then 0 else 4 * (4199 : ℤ)) := by
  have hz : ((TWO_Q * (gp + gm) + TWO_Q_2KM2 + (if same then 0 else B2_4P) : ℕ) : ℤ) ≤
      ((B2_Q * a4 + TWO_Q_M * (sp12 + sm12) : ℕ) : ℤ) := Int.ofNat_le.mpr h
  cases same <;> simp only [Bool.false_eq_true, ↓reduceIte] at hz ⊢ <;>
    push_cast at hz ⊢ <;>
    norm_num [TWO_Q, TWO_Q_M, TWO_Q_2KM2, B2_Q, B2_4P, M_BIAS, K_DIM] at hz ⊢ <;> linarith

private lemma pair_ineq_C_of_nat (gp gm sp12 sm12 c4 : ℕ)
    (h : TWO_Q * gp + TWO_Q_M * sm12 + B2_4P ≤
         B2_Q * c4 + (TWO_Q * gm + TWO_Q_M * sp12)) :
    2 * (1000 : ℤ) * (((gp : ℤ) - (M_BIAS : ℤ) * (sp12 : ℤ) + (K_DIM : ℤ) * (M_BIAS : ℤ) * (M_BIAS : ℤ)) -
                      ((gm : ℤ) - (M_BIAS : ℤ) * (sm12 : ℤ) + (K_DIM : ℤ) * (M_BIAS : ℤ) * (M_BIAS : ℤ))) ≤
    (100000 : ℤ) ^ 2 * ((1000 : ℤ) * (c4 : ℤ) - 4 * (4199 : ℤ)) := by
  have hz : ((TWO_Q * gp + TWO_Q_M * sm12 + B2_4P : ℕ) : ℤ) ≤
      ((B2_Q * c4 + (TWO_Q * gm + TWO_Q_M * sp12) : ℕ) : ℤ) := Int.ofNat_le.mpr h
  push_cast at hz ⊢
  norm_num [TWO_Q, TWO_Q_M, B2_Q, B2_4P, M_BIAS, K_DIM] at hz ⊢
  linarith

/-- Soundness of `checkPair`: if `checkPair (mkRow i.1 cp_i cm_i) (mkRow j.1 cp_j cm_j) = true`,
then BOTH integer Cholesky matrix inequalities (`A` and `C`) hold for `(i, j)` and `(j, i)`. -/
theorem checkPair_sound (i j : Fin (2 ^ (9 - 1))) (cp_i cm_i cp_j cm_j : ℕ)
    (hchk : checkPair (mkRow i.1 cp_i cm_i) (mkRow j.1 cp_j cm_j) = true) :
    let Lp_i := unpackEntry cp_i (i.1 + 1)
    let Lp_j := unpackEntry cp_j (j.1 + 1)
    let Lm_i := unpackEntry cm_i (i.1 + 1)
    let Lm_j := unpackEntry cm_j (j.1 + 1)
    (2 * (1000 : ℤ) * (∑ k : Fin (2 ^ (9 - 1)), Lp_i k * Lp_j k +
                       ∑ k : Fin (2 ^ (9 - 1)), Lm_i k * Lm_j k) ≤
      (100000 : ℤ) ^ 2 * ((1000 : ℤ) * (dirA4 9 i j : ℤ) - if i = j then 0 else 4 * (4199 : ℤ))) ∧
    (2 * (1000 : ℤ) * (∑ k : Fin (2 ^ (9 - 1)), Lp_j k * Lp_i k +
                       ∑ k : Fin (2 ^ (9 - 1)), Lm_j k * Lm_i k) ≤
      (100000 : ℤ) ^ 2 * ((1000 : ℤ) * (dirA4 9 j i : ℤ) - if j = i then 0 else 4 * (4199 : ℤ))) ∧
    (2 * (1000 : ℤ) * (∑ k : Fin (2 ^ (9 - 1)), Lp_i k * Lp_j k -
                       ∑ k : Fin (2 ^ (9 - 1)), Lm_i k * Lm_j k) ≤
      (100000 : ℤ) ^ 2 * ((1000 : ℤ) * (dirC4 9 i j : ℤ) - 4 * (4199 : ℤ))) ∧
    (2 * (1000 : ℤ) * (∑ k : Fin (2 ^ (9 - 1)), Lp_j k * Lp_i k -
                       ∑ k : Fin (2 ^ (9 - 1)), Lm_j k * Lm_i k) ≤
      (100000 : ℤ) ^ 2 * ((1000 : ℤ) * (dirC4 9 j i : ℤ) - 4 * (4199 : ℤ))) := by
  have hi_le : i.1 + 1 ≤ K_DIM := i.2
  have hj_le : j.1 + 1 ≤ K_DIM := j.2
  obtain ⟨hpp_i, hqp_i, hsp_i, hltp_i⟩ := unpackRow_spec cp_i (i.1 + 1) hi_le
  obtain ⟨hpp_j, hqp_j, hsp_j, hltp_j⟩ := unpackRow_spec cp_j (j.1 + 1) hj_le
  obtain ⟨hpm_i, hqm_i, hsm_i, hltm_i⟩ := unpackRow_spec cm_i (i.1 + 1) hi_le
  obtain ⟨hpm_j, hqm_j, hsm_j, hltm_j⟩ := unpackRow_spec cm_j (j.1 + 1) hj_le
  have hgp : kdot (mkRow i.1 cp_i cm_i).pp (mkRow j.1 cp_j cm_j).qp =
      ∑ k : Fin K_DIM,
        (unpackEntry cp_i (i.1 + 1) k + (M_BIAS : ℤ)).toNat *
        (unpackEntry cp_j (j.1 + 1) k + (M_BIAS : ℤ)).toNat := by
    simp only [kdot, mkRow, nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq, shiftDiv_eq]
    rw [hpp_i, hqp_j]
    exact kronecker_dot_eq (by norm_num [K_DIM]) kronecker_param_lt _ _ hltp_i hltp_j
  have hgm : kdot (mkRow i.1 cp_i cm_i).pm (mkRow j.1 cp_j cm_j).qm =
      ∑ k : Fin K_DIM,
        (unpackEntry cm_i (i.1 + 1) k + (M_BIAS : ℤ)).toNat *
        (unpackEntry cm_j (j.1 + 1) k + (M_BIAS : ℤ)).toNat := by
    simp only [kdot, mkRow, nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq, shiftDiv_eq]
    rw [hpm_i, hqm_j]
    exact kronecker_dot_eq (by norm_num [K_DIM]) kronecker_param_lt _ _ hltm_i hltm_j
  have hsame_eq : Nat.beq (mkRow i.1 cp_i cm_i).idx (mkRow j.1 cp_j cm_j).idx = decide (i = j) := by
    simp only [mkRow]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : Nat.beq i.1 j.1 = false :=
        (nat_beq_eq_false i.1 j.1).mpr (fun h => hij (Fin.ext h))
      simp [hne, hij]
  have ha4 : (if Nat.beq (mkRow i.1 cp_i cm_i).idx (mkRow j.1 cp_j cm_j).idx then 36
      else Nat.add (dirHalf (mkRow i.1 cp_i cm_i).tr (mkRow j.1 cp_j cm_j).tr)
                   (dirHalf (mkRow j.1 cp_j cm_j).tr (mkRow i.1 cp_i cm_i).tr)) =
      dirA4 9 i j := by
    rw [hsame_eq]
    simp only [mkRow, dirA4]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, decide_false, Bool.false_eq_true, ↓reduceIte, dirHalf_trajOf_eq, nat_add_eq]
  have hc4 : Nat.add 2 (dirHalf (mkRow j.1 cp_j cm_j).ntr (mkRow i.1 cp_i cm_i).tr) =
      dirC4 9 i j := by
    simp only [mkRow, dirC4, dirHalf_negTrajOf_eq, dirHalfNat_pos_neg_eq_two (by decide : 1 ≤ 9),
      nat_add_eq]
  simp only [checkPair, Bool.and_eq_true, Nat.ble_eq] at hchk
  obtain ⟨hle1_nat, hle2_nat⟩ := hchk
  rw [ha4, hsame_eq, hgp, hgm] at hle1_nat
  rw [hc4, hgp, hgm] at hle2_nat
  have hsp_i' : (mkRow i.1 cp_i cm_i).sp = ∑ k : Fin K_DIM, (unpackEntry cp_i (i.1 + 1) k + (M_BIAS : ℤ)).toNat := by
    simpa [mkRow, nat_add_eq] using hsp_i
  have hsp_j' : (mkRow j.1 cp_j cm_j).sp = ∑ k : Fin K_DIM, (unpackEntry cp_j (j.1 + 1) k + (M_BIAS : ℤ)).toNat := by
    simpa [mkRow, nat_add_eq] using hsp_j
  have hsm_i' : (mkRow i.1 cp_i cm_i).sm = ∑ k : Fin K_DIM, (unpackEntry cm_i (i.1 + 1) k + (M_BIAS : ℤ)).toNat := by
    simpa [mkRow, nat_add_eq] using hsm_i
  have hsm_j' : (mkRow j.1 cp_j cm_j).sm = ∑ k : Fin K_DIM, (unpackEntry cm_j (j.1 + 1) k + (M_BIAS : ℤ)).toNat := by
    simpa [mkRow, nat_add_eq] using hsm_j
  rw [hsp_i', hsp_j', hsm_i', hsm_j'] at hle1_nat hle2_nat
  simp only [nat_add_eq, nat_mul_eq] at hle1_nat hle2_nat
  have hdotP := signed_dot_from_biased (M_BIAS : ℤ)
    (unpackEntry cp_i (i.1 + 1)) (unpackEntry cp_j (j.1 + 1))
    (fun k => (unpackEntry cp_i (i.1 + 1) k + (M_BIAS : ℤ)).toNat)
    (fun k => (unpackEntry cp_j (j.1 + 1) k + (M_BIAS : ℤ)).toNat)
    (fun k => by rw [unpackEntry_add_bias_toNat, unpackEntry_add_bias])
    (fun k => by rw [unpackEntry_add_bias_toNat, unpackEntry_add_bias])
  have hdotM := signed_dot_from_biased (M_BIAS : ℤ)
    (unpackEntry cm_i (i.1 + 1)) (unpackEntry cm_j (j.1 + 1))
    (fun k => (unpackEntry cm_i (i.1 + 1) k + (M_BIAS : ℤ)).toNat)
    (fun k => (unpackEntry cm_j (j.1 + 1) k + (M_BIAS : ℤ)).toNat)
    (fun k => by rw [unpackEntry_add_bias_toNat, unpackEntry_add_bias])
    (fun k => by rw [unpackEntry_add_bias_toNat, unpackEntry_add_bias])
  have hA_ij :
      2 * (1000 : ℤ) * (∑ k : Fin (2 ^ (9 - 1)), unpackEntry cp_i (i.1 + 1) k * unpackEntry cp_j (j.1 + 1) k +
                        ∑ k : Fin (2 ^ (9 - 1)), unpackEntry cm_i (i.1 + 1) k * unpackEntry cm_j (j.1 + 1) k) ≤
      (100000 : ℤ) ^ 2 * ((1000 : ℤ) * (dirA4 9 i j : ℤ) - if i = j then 0 else 4 * (4199 : ℤ)) := by
    change 2 * (1000 : ℤ) * (∑ k : Fin K_DIM, unpackEntry cp_i (i.1 + 1) k * unpackEntry cp_j (j.1 + 1) k +
                             ∑ k : Fin K_DIM, unpackEntry cm_i (i.1 + 1) k * unpackEntry cm_j (j.1 + 1) k) ≤ _
    rw [hdotP, hdotM]
    have h := pair_ineq_A_of_nat (decide (i = j)) _ _ _ _ _ hle1_nat
    simp only [decide_eq_true_eq] at h
    exact h
  have hC_ij :
      2 * (1000 : ℤ) * (∑ k : Fin (2 ^ (9 - 1)), unpackEntry cp_i (i.1 + 1) k * unpackEntry cp_j (j.1 + 1) k -
                        ∑ k : Fin (2 ^ (9 - 1)), unpackEntry cm_i (i.1 + 1) k * unpackEntry cm_j (j.1 + 1) k) ≤
      (100000 : ℤ) ^ 2 * ((1000 : ℤ) * (dirC4 9 i j : ℤ) - 4 * (4199 : ℤ)) := by
    change 2 * (1000 : ℤ) * (∑ k : Fin K_DIM, unpackEntry cp_i (i.1 + 1) k * unpackEntry cp_j (j.1 + 1) k -
                             ∑ k : Fin K_DIM, unpackEntry cm_i (i.1 + 1) k * unpackEntry cm_j (j.1 + 1) k) ≤ _
    rw [hdotP, hdotM]
    exact pair_ineq_C_of_nat _ _ _ _ _ hle2_nat
  have hcommP : ∑ k : Fin (2 ^ (9 - 1)), unpackEntry cp_j (j.1 + 1) k * unpackEntry cp_i (i.1 + 1) k =
      ∑ k : Fin (2 ^ (9 - 1)), unpackEntry cp_i (i.1 + 1) k * unpackEntry cp_j (j.1 + 1) k :=
    Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hcommM : ∑ k : Fin (2 ^ (9 - 1)), unpackEntry cm_j (j.1 + 1) k * unpackEntry cm_i (i.1 + 1) k =
      ∑ k : Fin (2 ^ (9 - 1)), unpackEntry cm_i (i.1 + 1) k * unpackEntry cm_j (j.1 + 1) k :=
    Finset.sum_congr rfl fun k _ => mul_comm _ _
  refine ⟨hA_ij, ?_, hC_ij, ?_⟩
  · rw [hcommP, hcommM, dirA4_symm 9 j i]
    by_cases hij : i = j
    · subst hij; simpa using hA_ij
    · have hji : j ≠ i := Ne.symm hij
      simpa [hij, hji] using hA_ij
  · rw [hcommP, hcommM, dirC4_symm 9 j i]
    exact hC_ij

/-! ## Range-Checker Soundness for Sharded Upper-Triangular Verification -/

private lemma checkRowVs_sound (r1 : RowData) (rows : List RowData)
    (h : checkRowVs r1 rows = true) :
    ∀ k (hk : k < rows.length), checkPair r1 rows[k] = true := by
  induction rows with
  | nil => intro k hk; cases hk
  | cons r2 rest ih =>
    simp only [checkRowVs] at h
    split at h
    · rename_i hpair
      intro k hk
      cases k with
      | zero => exact hpair
      | succ k' => exact ih h k' (Nat.lt_of_succ_lt_succ hk)
    · cases h

private lemma indexedRows_length (s : ℕ) (xs : List (ℕ × ℕ)) :
    (indexedRows s xs).length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x rest ih => simp [indexedRows, ih]

private lemma indexedRows_getElem (s : ℕ) (xs : List (ℕ × ℕ)) (m : ℕ) (hm : m < xs.length) :
    (indexedRows s xs)[m]'(by rw [indexedRows_length]; exact hm) =
      mkRow (s + m) xs[m].1 xs[m].2 := by
  induction xs generalizing s m with
  | nil => cases hm
  | cons x rest ih =>
    cases m with
    | zero => simp [indexedRows]
    | succ m' =>
      simp only [indexedRows, List.getElem_cons_succ, nat_add_eq]
      rw [ih (s + 1) m' (Nat.lt_of_succ_lt_succ hm)]
      have : s + 1 + m' = s + (m' + 1) := by omega
      rw [this]

private lemma checkRangeGo_sound (lo hi offset : ℕ) (rows : List RowData)
    (hidx : ∀ m (hm : m < rows.length), rows[m].idx = offset + m)
    (hchk : checkRangeGo lo hi rows = true)
    {a b : ℕ} (ha_lo : lo ≤ offset + a) (ha_hi : offset + a < hi)
    (hab : a ≤ b) (hb : b < rows.length) :
    checkPair (rows[a]'(Nat.lt_of_le_of_lt hab hb)) (rows[b]'hb) = true := by
  induction rows generalizing offset a b with
  | nil => cases hb
  | cons r rest ih =>
    have hr_idx : r.idx = offset := by simpa using hidx 0 (Nat.zero_lt_succ _)
    have hrest_idx : ∀ m (hm : m < rest.length), rest[m].idx = (offset + 1) + m := by
      intro m hm
      have := hidx (m + 1) (Nat.succ_lt_succ hm)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    simp only [checkRangeGo, hr_idx] at hchk
    have hnot_hi : Nat.ble hi offset = false :=
      (nat_ble_eq_false hi offset).mpr (by omega)
    rw [hnot_hi] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    cases a with
    | zero =>
      have hlo : Nat.ble lo offset = true := Nat.ble_eq.mpr (by omega)
      rw [hlo] at hchk
      simp only [↓reduceIte] at hchk
      split at hchk
      · rename_i hrow
        exact checkRowVs_sound r (r :: rest) hrow b hb
      · cases hchk
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        have hchk_rest : checkRangeGo lo hi rest = true := by
          split at hchk
          · split at hchk
            · exact hchk
            · cases hchk
          · exact hchk
        exact ih (offset + 1) hrest_idx hchk_rest
          (by omega) (by omega) (Nat.le_of_succ_le_succ hab) (Nat.lt_of_succ_lt_succ hb)

/-- Soundness of sharded `checkRangeGo` over `indexedRows 0 data`. -/
theorem checkRangeGo_indexedRows_sound (data : List (ℕ × ℕ)) (lo hi : ℕ)
    (hchk : checkRangeGo lo hi (indexedRows 0 data) = true)
    {i j : ℕ} (hi_lo : lo ≤ i) (hi_hi : i < hi) (hij : i ≤ j) (hj : j < data.length) :
    checkPair (mkRow i (data.getD i (0, 0)).1 (data.getD i (0, 0)).2)
              (mkRow j (data.getD j (0, 0)).1 (data.getD j (0, 0)).2) = true := by
  have hi_lt : i < data.length := Nat.lt_of_le_of_lt hij hj
  have hidx : ∀ m (hm : m < (indexedRows 0 data).length), (indexedRows 0 data)[m].idx = 0 + m := by
    intro m hm
    have hm' : m < data.length := by rwa [indexedRows_length] at hm
    rw [indexedRows_getElem 0 data m hm']
    rfl
  have hpair := checkRangeGo_sound lo hi 0 (indexedRows 0 data) hidx hchk
    (by omega) (by omega) hij (by rw [indexedRows_length]; exact hj)
  rw [indexedRows_getElem 0 data i hi_lt, indexedRows_getElem 0 data j hj] at hpair
  simp only [Nat.zero_add] at hpair
  have hdi : data.getD i (0, 0) = data[i] := by simp [List.getD_eq_getElem?_getD, hi_lt]
  have hdj : data.getD j (0, 0) = data[j] := by simp [List.getD_eq_getElem?_getD, hj]
  rw [hdi, hdj]
  exact hpair

end AlpernRendezvous
