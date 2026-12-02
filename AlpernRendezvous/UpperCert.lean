module

public import AlpernRendezvous.MarkovianUpper
public import AlpernRendezvous.UpperCertData
public import AlpernRendezvous.UpperCertPrefixMMMM
public import AlpernRendezvous.UpperCertPrefixMMMPPM
public import AlpernRendezvous.UpperCertPrefixMMMPPPM
public import AlpernRendezvous.UpperCertPrefixMMMPPPP
public import AlpernRendezvous.UpperCertPrefixMMPMM
public import AlpernRendezvous.UpperCertPrefixMMPMPMM
public import AlpernRendezvous.UpperCertPrefixMMPMPMP
public import AlpernRendezvous.UpperCertPrefixMMPMPP
public import AlpernRendezvous.UpperCertPrefixMMPP
public import AlpernRendezvous.UpperCertPrefixMPMMM
public import AlpernRendezvous.UpperCertPrefixMPMMP
public import AlpernRendezvous.UpperCertPrefixPMMM

/-!
# World-Record Upper Bound `R^s ≤ 4.25452` for Alpern's Symmetric Rendezvous Problem

This file combines the 12 kernel-verified dyadic-prefix shards of the `n = 18` distance-preserving
clique (`K = 372`, `D = 10000`, `numM = 1697999546`, `numP = 894828`), proves the soundness bridge
from the pure-`Nat` certificate checker in `UpperCertData` to the general `n`-Markovian renewal
theorem `symmetricRendezvousValue_le_markov`, and deduces the headline upper bound:

```lean
theorem symmetricRendezvousValue_le :
    symmetricRendezvousValue ≤ ENNReal.ofReal (425452 / 100000)
```

beating Han–Du–Vera–Zuluaga (*Operations Research* 2008, `4.2574`) by `0.00288`.
-/

set_option autoImplicit false

@[expose] public section

namespace AlpernRendezvous

/-! ## Reconstructing Generators from Shifted Trajectories -/

/-- Reconstruct the length-18 step sequence `Fin 18 → Bool` from a shifted trajectory
`[20 + P(1), ..., 20 + P(18)]`. -/
def genOfTraj (tr : List Nat) (t : Fin 18) : Bool :=
  let prev := if t.1 = 0 then 20 else tr.getD (t.1 - 1) 20
  tr.getD t.1 20 == prev + 1

private lemma checkEntries_mem {L : List UpperEntry} (h : checkEntries L = true) :
    ∀ e ∈ L,
      0 < e.w ∧ e.rowM < 10000000 ∧
      (∃ xt, e.tr = 21 :: xt) ∧
      checkTraj 20 e.tr 18 = true := by
  induction L with
  | nil => intro e he; cases he
  | cons a rest ih =>
    simp only [checkEntries, Bool.and_eq_true, Nat.blt_eq] at h
    rcases h with ⟨⟨⟨⟨hw, hrm⟩, hhead⟩, htr⟩, hrest⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | hmem
    · refine ⟨hw, hrm, ?_, htr⟩
      split at hhead
      · rename_i tail htail
        exact ⟨tail, htail⟩
      · cases hhead
    · exact ih hrest e hmem

private lemma checkTraj_length {prev : Nat} {tr : List Nat} {m : Nat}
    (h : checkTraj prev tr m = true) : tr.length = m := by
  induction m generalizing prev tr with
  | zero =>
    cases tr with
    | nil => rfl
    | cons _ _ => simp [checkTraj] at h
  | succ m ih =>
    cases tr with
    | nil => simp [checkTraj] at h
    | cons q qs =>
      simp only [checkTraj, Bool.and_eq_true] at h
      simp [ih h.2]

private lemma checkTraj_step {prev : Nat} {tr : List Nat} {m : Nat}
    (h : checkTraj prev tr m = true) :
    ∀ (k : Nat) (hk : k < tr.length),
      let p := if _ : k = 0 then prev else tr[k - 1]'(by omega)
      tr[k] = p + 1 ∨ p = tr[k] + 1 := by
  induction m generalizing prev tr with
  | zero =>
    cases tr with
    | nil => intro k hk; simp at hk
    | cons _ _ => simp [checkTraj] at h
  | succ m ih =>
    cases tr with
    | nil => simp [checkTraj] at h
    | cons q qs =>
      simp only [checkTraj, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      intro k hk
      cases k with
      | zero => simpa using h.1
      | succ k' =>
        have hk' : k' < qs.length := by simpa using hk
        have hrec := ih h.2 k' hk'
        cases k' with
        | zero => simpa using hrec
        | succ k'' => simpa using hrec

private lemma getD_eq_getElem_nat (l : List Nat) (k d : Nat) (hk : k < l.length) :
    l.getD k d = l[k] := by
  simp [List.getD, List.getElem?_eq_getElem hk]

private lemma checkTraj_prefixIntPos {tr : List Nat} (h : checkTraj 20 tr 18 = true) :
    ∀ (k : Nat) (hk : k < tr.length),
      (tr[k] : ℤ) = 20 + prefixIntPos (genOfTraj tr) (k + 1) := by
  have hlen : tr.length = 18 := checkTraj_length h
  have haux : ∀ (t : Nat) (ht : t ≤ 18),
      ((if h0 : t = 0 then 20 else tr[t - 1]'(by omega) : Nat) : ℤ) =
        20 + prefixIntPos (genOfTraj tr) t := by
    intro t ht
    induction t with
    | zero => simp [prefixIntPos]
    | succ t ih =>
      have hlt : t < 18 := by omega
      have htk : t < tr.length := by omega
      have ih' := ih (by omega)
      set prev : Nat := if h0 : t = 0 then 20 else tr[t - 1]'(by omega)
      have hstep := checkTraj_step h t htk
      have hprev_getD : (if t = 0 then 20 else tr.getD (t - 1) 20) = prev := by
        by_cases h0 : t = 0
        · simp [prev, h0]
        · simp only [prev, h0, ↓reduceDIte, ite_false]
          exact getD_eq_getElem_nat tr (t - 1) 20 (by omega)
      have hcur_getD : tr.getD t 20 = tr[t]'htk :=
        getD_eq_getElem_nat tr t 20 htk
      have hgen : genOfTraj tr ⟨t, hlt⟩ = (tr[t]'htk == prev + 1) := by
        unfold genOfTraj
        dsimp only
        rw [hprev_getD, hcur_getD]
      rw [prefixIntPos, dite_eq_left hlt, hgen]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      rcases hstep with hup | hdn
      · have hb : (tr[t]'htk == prev + 1) = true := beq_iff_eq.mpr hup
        rw [hb]
        simp only [stepInt, ite_true]
        omega
      · have hne : tr[t]'htk ≠ prev + 1 := by omega
        have hb : (tr[t]'htk == prev + 1) = false := beq_false_of_ne hne
        rw [hb]
        simp only [stepInt, Bool.false_eq_true, ite_false]
        omega
  intro k hk
  have h1 := haux (k + 1) (by omega)
  simpa using h1

/-! ## Soundness of Packed Pure-`Nat` Scanners (`meetPP`, `meetMM`, `meetMP`, `scanPair3`) -/

private def oriValAux (s₁ s₂ : ℤ) (g₁ g₂ : Fin 18 → Bool) (t : Nat) : Nat :=
  let out := blockOutcomeAux 18 s₁ s₂ g₁ g₂ t
  if out.2 = 0 then 10000000000000 + out.1
  else if s₁ * prefixIntPos g₁ 18 = s₂ * prefixIntPos g₂ 18 then 10000010000018
  else 0

private def oriVal (s₁ s₂ : ℤ) (g₁ g₂ : Fin 18 → Bool) : Nat :=
  oriValAux s₁ s₂ g₁ g₂ 0

private def meetGen (mp dp : Nat → Nat → Bool) (step : Nat) : List Nat → List Nat → Nat
  | a :: xs, b :: ys =>
    match mp a b with
    | true => Nat.add 10000000000000 step
    | false =>
      match xs with
      | [] => match dp a b with | true => 10000010000018 | false => 0
      | _ => meetGen mp dp (Nat.add step 1) xs ys
  | _, _ => 0

private lemma meetPP_eq_gen (step : Nat) (xs ys : List Nat) :
    meetPP step xs ys = meetGen (fun a b => Nat.beq a (Nat.add b 2)) Nat.beq step xs ys := by
  induction xs generalizing ys step with
  | nil => cases ys <;> rfl
  | cons a xs ih =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      simp only [meetPP, meetGen]
      cases Nat.beq a (Nat.add b 2) with
      | true => rfl
      | false =>
        cases xs with
        | nil => rfl
        | cons x xs' => exact ih (Nat.add step 1) ys

private lemma meetMM_eq_gen (step : Nat) (xs ys : List Nat) :
    meetMM step xs ys = meetGen (fun a b => Nat.beq b (Nat.add a 2)) Nat.beq step xs ys := by
  induction xs generalizing ys step with
  | nil => cases ys <;> rfl
  | cons a xs ih =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      simp only [meetMM, meetGen]
      cases Nat.beq b (Nat.add a 2) with
      | true => rfl
      | false =>
        cases xs with
        | nil => rfl
        | cons x xs' => exact ih (Nat.add step 1) ys

private lemma meetMP_eq_gen (step : Nat) (xs ys : List Nat) :
    meetMP step xs ys =
      meetGen (fun a b => Nat.beq (Nat.add a b) 38) (fun a b => Nat.beq (Nat.add a b) 40)
        step xs ys := by
  induction xs generalizing ys step with
  | nil => cases ys <;> rfl
  | cons a xs ih =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      simp only [meetMP, meetGen]
      cases Nat.beq (Nat.add a b) 38 with
      | true => rfl
      | false =>
        cases xs with
        | nil => rfl
        | cons x xs' => exact ih (Nat.add step 1) ys

private lemma meetGen_eq {mp dp : Nat → Nat → Bool} {s₁ s₂ : ℤ} {g₁ g₂ : Fin 18 → Bool}
    (hmp : ∀ (a b : Nat) (p₁ p₂ : ℤ), (a : ℤ) = 20 + p₁ → (b : ℤ) = 20 + p₂ →
      (mp a b = true ↔ s₁ * p₁ = 2 + s₂ * p₂))
    (hdp : ∀ (a b : Nat) (p₁ p₂ : ℤ), (a : ℤ) = 20 + p₁ → (b : ℤ) = 20 + p₂ →
      (dp a b = true ↔ s₁ * p₁ = s₂ * p₂))
    {step : Nat} {xs ys : List Nat}
    (hstep1 : 1 ≤ step) (hstep18 : step ≤ 18)
    (hlenx : xs.length + step = 19) (hleny : ys.length + step = 19)
    (hxs : ∀ (k : Nat) (hk : k < xs.length), (xs[k] : ℤ) = 20 + prefixIntPos g₁ (step + k))
    (hys : ∀ (k : Nat) (hk : k < ys.length), (ys[k] : ℤ) = 20 + prefixIntPos g₂ (step + k)) :
    meetGen mp dp step xs ys = oriValAux s₁ s₂ g₁ g₂ (step - 1) := by
  induction xs generalizing ys step with
  | nil => simp at hlenx; omega
  | cons a xs' ih =>
    cases ys with
    | nil => simp at hleny; omega
    | cons b ys' =>
      have ha : (a : ℤ) = 20 + prefixIntPos g₁ step := by
        have h0 := hxs 0 (by simp); simpa using h0
      have hb : (b : ℤ) = 20 + prefixIntPos g₂ step := by
        have h0 := hys 0 (by simp); simpa using h0
      have hlt : step - 1 < 18 := by omega
      have hsub : step - 1 + 1 = step := by omega
      simp only [meetGen, oriValAux]
      rw [blockOutcomeAux, ite_eq_left hlt, hsub]
      cases hmp_val : mp a b with
      | true =>
        have hmeet : s₁ * prefixIntPos g₁ step = 2 + s₂ * prefixIntPos g₂ step :=
          (hmp a b _ _ ha hb).mp hmp_val
        rw [ite_eq_left hmeet]
        simp
      | false =>
        have hno : ¬ (s₁ * prefixIntPos g₁ step = 2 + s₂ * prefixIntPos g₂ step) := by
          intro hEq
          have := (hmp a b _ _ ha hb).mpr hEq
          rw [hmp_val] at this
          exact Bool.false_ne_true this
        rw [ite_eq_right hno]
        cases xs' with
        | nil =>
          have hstep_eq : step = 18 := by simp at hlenx; omega
          subst hstep_eq
          rw [blockOutcomeAux, ite_eq_right (lt_irrefl 18)]
          simp only [one_ne_zero, ↓reduceIte]
          cases hdp_val : dp a b with
          | true =>
            have hdp_eq : s₁ * prefixIntPos g₁ 18 = s₂ * prefixIntPos g₂ 18 :=
              (hdp a b _ _ ha hb).mp hdp_val
            rw [ite_eq_left hdp_eq]
          | false =>
            have hdp_ne : ¬ (s₁ * prefixIntPos g₁ 18 = s₂ * prefixIntPos g₂ 18) := by
              intro hEq
              have := (hdp a b _ _ ha hb).mpr hEq
              rw [hdp_val] at this
              exact Bool.false_ne_true this
            rw [ite_eq_right hdp_ne]
        | cons x xs'' =>
          have hstep_lt : step + 1 ≤ 18 := by simp at hlenx; omega
          have hrec := ih (ys := ys') (step := step + 1) (by omega) hstep_lt
            (by simp at hlenx ⊢; omega) (by simp at hleny ⊢; omega)
            (fun k hk => by
              have h1 := hxs (k + 1) (by simpa using Nat.succ_lt_succ hk)
              have hidx : step + (k + 1) = step + 1 + k := by omega
              simpa [hidx] using h1)
            (fun k hk => by
              have h1 := hys (k + 1) (by simpa using Nat.succ_lt_succ hk)
              have hidx : step + (k + 1) = step + 1 + k := by omega
              simpa [hidx] using h1)
          simpa [oriValAux, Nat.add_sub_cancel] using hrec

private lemma scanPair3_eq {tr₁ tr₂ : List Nat}
    (h1 : checkTraj 20 tr₁ 18 = true) (h2 : checkTraj 20 tr₂ 18 = true)
    (hh1 : ∃ xt, tr₁ = 21 :: xt) (hh2 : ∃ yt, tr₂ = 21 :: yt) :
    scanPair3 tr₁ tr₂ =
      oriVal 1 1 (genOfTraj tr₁) (genOfTraj tr₂) +
      oriVal (-1) (-1) (genOfTraj tr₁) (genOfTraj tr₂) +
      oriVal 1 (-1) (genOfTraj tr₁) (genOfTraj tr₂) +
      oriVal (-1) 1 (genOfTraj tr₁) (genOfTraj tr₂) := by
  rcases hh1 with ⟨xt, rfl⟩
  rcases hh2 with ⟨yt, rfl⟩
  set g₁ := genOfTraj (21 :: xt)
  set g₂ := genOfTraj (21 :: yt)
  have hlen1 : (21 :: xt).length = 18 := checkTraj_length h1
  have hlen2 : (21 :: yt).length = 18 := checkTraj_length h2
  have hxt_len : xt.length + 2 = 19 := by simp at hlen1; omega
  have hyt_len : yt.length + 2 = 19 := by simp at hlen2; omega
  have hp1_1 : prefixIntPos g₁ 1 = 1 := by
    have h0 := checkTraj_prefixIntPos h1 0 (by omega)
    simp only [List.getElem_cons_zero] at h0
    change (21 : ℤ) = 20 + prefixIntPos g₁ 1 at h0
    omega
  have hp2_1 : prefixIntPos g₂ 1 = 1 := by
    have h0 := checkTraj_prefixIntPos h2 0 (by omega)
    simp only [List.getElem_cons_zero] at h0
    change (21 : ℤ) = 20 + prefixIntPos g₂ 1 at h0
    omega
  have hxt_pos : ∀ (k : Nat) (hk : k < xt.length),
      (xt[k] : ℤ) = 20 + prefixIntPos g₁ (2 + k) := by
    intro k hk
    have hk1 : k + 1 < (21 :: xt).length := by simpa using Nat.succ_lt_succ hk
    have hpos := checkTraj_prefixIntPos h1 (k + 1) hk1
    have hidx : k + 1 + 1 = 2 + k := by omega
    rw [hidx] at hpos
    simpa [g₁] using hpos
  have hyt_pos : ∀ (k : Nat) (hk : k < yt.length),
      (yt[k] : ℤ) = 20 + prefixIntPos g₂ (2 + k) := by
    intro k hk
    have hk1 : k + 1 < (21 :: yt).length := by simpa using Nat.succ_lt_succ hk
    have hpos := checkTraj_prefixIntPos h2 (k + 1) hk1
    have hidx : k + 1 + 1 = 2 + k := by omega
    rw [hidx] at hpos
    simpa [g₂] using hpos
  have hPP : meetPP 2 xt yt = oriVal 1 1 g₁ g₂ := by
    rw [meetPP_eq_gen]
    have hgen := meetGen_eq
      (mp := fun a b => Nat.beq a (Nat.add b 2)) (dp := Nat.beq)
      (s₁ := 1) (s₂ := 1) (g₁ := g₁) (g₂ := g₂)
      (fun a b p₁ p₂ ha hb => by rw [Nat.beq_eq]; change a = b + 2 ↔ _; omega)
      (fun a b p₁ p₂ ha hb => by rw [Nat.beq_eq]; omega)
      (by omega) (by omega) hxt_len hyt_len hxt_pos hyt_pos
    rw [hgen]
    have hout : blockOutcomeAux 18 1 1 g₁ g₂ 0 = blockOutcomeAux 18 1 1 g₁ g₂ 1 := by
      rw [blockOutcomeAux, ite_eq_left (by omega)]
      simp only [Nat.zero_add, hp1_1, hp2_1]
      rw [ite_eq_right (by omega)]
    simp only [oriVal, oriValAux, hout]
  have hMM : meetMM 2 xt yt = oriVal (-1) (-1) g₁ g₂ := by
    rw [meetMM_eq_gen]
    have hgen := meetGen_eq
      (mp := fun a b => Nat.beq b (Nat.add a 2)) (dp := Nat.beq)
      (s₁ := -1) (s₂ := -1) (g₁ := g₁) (g₂ := g₂)
      (fun a b p₁ p₂ ha hb => by rw [Nat.beq_eq]; change b = a + 2 ↔ _; omega)
      (fun a b p₁ p₂ ha hb => by rw [Nat.beq_eq]; omega)
      (by omega) (by omega) hxt_len hyt_len hxt_pos hyt_pos
    rw [hgen]
    have hout : blockOutcomeAux 18 (-1) (-1) g₁ g₂ 0 = blockOutcomeAux 18 (-1) (-1) g₁ g₂ 1 := by
      rw [blockOutcomeAux, ite_eq_left (by omega)]
      simp only [Nat.zero_add, hp1_1, hp2_1]
      rw [ite_eq_right (by omega)]
    simp only [oriVal, oriValAux, hout]
  have hMP : meetMP 2 xt yt = oriVal (-1) 1 g₁ g₂ := by
    rw [meetMP_eq_gen]
    have hgen := meetGen_eq
      (mp := fun a b => Nat.beq (Nat.add a b) 38) (dp := fun a b => Nat.beq (Nat.add a b) 40)
      (s₁ := -1) (s₂ := 1) (g₁ := g₁) (g₂ := g₂)
      (fun a b p₁ p₂ ha hb => by rw [Nat.beq_eq]; change a + b = 38 ↔ _; omega)
      (fun a b p₁ p₂ ha hb => by rw [Nat.beq_eq]; change a + b = 40 ↔ _; omega)
      (by omega) (by omega) hxt_len hyt_len hxt_pos hyt_pos
    rw [hgen]
    have hout : blockOutcomeAux 18 (-1) 1 g₁ g₂ 0 = blockOutcomeAux 18 (-1) 1 g₁ g₂ 1 := by
      rw [blockOutcomeAux, ite_eq_left (by omega)]
      simp only [Nat.zero_add, hp1_1, hp2_1]
      rw [ite_eq_right (by omega)]
    simp only [oriVal, oriValAux, hout]
  have hPM : oriVal 1 (-1) g₁ g₂ = 10000000000001 := by
    have hout : blockOutcomeAux 18 1 (-1) g₁ g₂ 0 = (1, 0) := by
      rw [blockOutcomeAux, ite_eq_left (by omega)]
      simp only [Nat.zero_add, hp1_1, hp2_1]
      rw [ite_eq_left (by omega)]
    simp [oriVal, oriValAux, hout]
  simp only [scanPair3]
  change 10000000000001 + (meetPP 2 xt yt + (meetMM 2 xt yt + meetMP 2 xt yt)) = _
  rw [hPP, hMM, hMP, hPM]
  omega

/-! ## Base-`(10^7, 10^13)` Decoding of Row Sums -/

private lemma oriVal_bounds (s₁ s₂ : ℤ) (g₁ g₂ : Fin 18 → Bool) :
    oriVal s₁ s₂ g₁ g₂ ≤
      10000000000000 + 10000000 * (blockOutcome 18 s₁ s₂ g₁ g₂).2 +
      (blockOutcome 18 s₁ s₂ g₁ g₂).1 ∧
    ((blockOutcome 18 s₁ s₂ g₁ g₂).1 ≤ 18) ∧
    ((blockOutcome 18 s₁ s₂ g₁ g₂).2 ≤ 1) ∧
    (((blockOutcome 18 s₁ s₂ g₁ g₂).2 = 1 →
        s₁ * prefixIntPos g₁ 18 = s₂ * prefixIntPos g₂ 18) →
      oriVal s₁ s₂ g₁ g₂ =
        10000000000000 + 10000000 * (blockOutcome 18 s₁ s₂ g₁ g₂).2 +
        (blockOutcome 18 s₁ s₂ g₁ g₂).1) ∧
    ((blockOutcome 18 s₁ s₂ g₁ g₂).2 = 1 →
      s₁ * prefixIntPos g₁ 18 ≠ s₂ * prefixIntPos g₂ 18 →
      oriVal s₁ s₂ g₁ g₂ = 0) := by
  unfold oriVal oriValAux
  rcases blockOutcome_spec 18 s₁ s₂ g₁ g₂ with
    ⟨h2, _, h1_le, _⟩ | ⟨h2, h1, _⟩
  · unfold blockOutcome at h2 h1_le
    refine ⟨?_, by unfold blockOutcome; omega, by unfold blockOutcome; omega, ?_, ?_⟩
    · simp only [blockOutcome, h2, ↓reduceIte]; omega
    · intro _; simp only [blockOutcome, h2, ↓reduceIte]
    · intro h2'; unfold blockOutcome at h2'; omega
  · unfold blockOutcome at h2 h1
    refine ⟨?_, by unfold blockOutcome; omega, by unfold blockOutcome; omega, ?_, ?_⟩
    · simp only [blockOutcome, h2, h1, one_ne_zero, ↓reduceIte]
      split_ifs <;> omega
    · intro hdp
      have heq := hdp (by unfold blockOutcome; exact h2)
      simp only [blockOutcome, h2, h1, one_ne_zero, ↓reduceIte, ite_eq_left heq]
    · intro _ hne
      simp only [h2, one_ne_zero, ↓reduceIte, ite_eq_right hne]

private lemma scanPair3_decode {tr₁ tr₂ : List Nat}
    (h1 : checkTraj 20 tr₁ 18 = true) (h2 : checkTraj 20 tr₂ 18 = true)
    (hh1 : ∃ xt, tr₁ = 21 :: xt) (hh2 : ∃ yt, tr₂ = 21 :: yt) :
    let g₁ := genOfTraj tr₁
    let g₂ := genOfTraj tr₂
    blockM4 18 g₁ g₂ ≤ 72 ∧
    blockP4 18 g₁ g₂ ≤ 4 ∧
    scanPair3 tr₁ tr₂ ≤ 40000000000000 + 10000000 * blockP4 18 g₁ g₂ + blockM4 18 g₁ g₂ ∧
    (IsDistancePreserving 18 g₁ g₂ →
      scanPair3 tr₁ tr₂ = 40000000000000 + 10000000 * blockP4 18 g₁ g₂ + blockM4 18 g₁ g₂) ∧
    (¬ IsDistancePreserving 18 g₁ g₂ →
      scanPair3 tr₁ tr₂ + 10000000000000 ≤
        40000000000000 + 10000000 * blockP4 18 g₁ g₂ + blockM4 18 g₁ g₂) := by
  intro g₁ g₂
  have hsc : scanPair3 tr₁ tr₂ =
      oriVal 1 1 g₁ g₂ + oriVal (-1) (-1) g₁ g₂ + oriVal 1 (-1) g₁ g₂ + oriVal (-1) 1 g₁ g₂ :=
    scanPair3_eq h1 h2 hh1 hh2
  obtain ⟨hb1, hm1, hp1, heq1, hfail1⟩ := oriVal_bounds 1 1 g₁ g₂
  obtain ⟨hb2, hm2, hp2, heq2, hfail2⟩ := oriVal_bounds (-1) (-1) g₁ g₂
  obtain ⟨hb3, hm3, hp3, heq3, hfail3⟩ := oriVal_bounds 1 (-1) g₁ g₂
  obtain ⟨hb4, hm4, hp4, heq4, hfail4⟩ := oriVal_bounds (-1) 1 g₁ g₂
  refine ⟨by unfold blockM4; omega, by unfold blockP4; omega, ?_, ?_, ?_⟩
  · rw [hsc]; unfold blockM4 blockP4; omega
  · intro hdp
    have e1 := heq1 (hdp 1 1 (Or.inl rfl) (Or.inl rfl))
    have e2 := heq2 (hdp (-1) (-1) (Or.inr rfl) (Or.inr rfl))
    have e3 := heq3 (hdp 1 (-1) (Or.inl rfl) (Or.inr rfl))
    have e4 := heq4 (hdp (-1) 1 (Or.inr rfl) (Or.inl rfl))
    rw [hsc, e1, e2, e3, e4]
    unfold blockM4 blockP4
    omega
  · intro hndp
    unfold IsDistancePreserving at hndp
    push Not at hndp
    rcases hndp with ⟨s₁, s₂, hs₁, hs₂, hunmet, hne⟩
    rw [hsc]
    unfold blockM4 blockP4
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
    · have hf := hfail1 hunmet hne; omega
    · have hf := hfail3 hunmet hne; omega
    · have hf := hfail4 hunmet hne; omega
    · have hf := hfail2 hunmet hne; omega

private lemma rowWOff_eq (rest : List UpperEntry) :
    rowWOff rest = 2 * (rest.map fun e => e.w).sum := by
  induction rest with
  | nil => rfl
  | cons e rest' ih =>
    simp only [rowWOff, List.map_cons, List.sum_cons]
    change 2 * e.w + rowWOff rest' = _
    rw [ih]
    omega

private lemma rowSumOff_decode {tr₁ : List Nat} {rest : List UpperEntry}
    (h1 : checkTraj 20 tr₁ 18 = true) (hh1 : ∃ xt, tr₁ = 21 :: xt)
    (hrest : ∀ e ∈ rest, 0 < e.w ∧ e.rowM < 10000000 ∧
      (∃ xt, e.tr = 21 :: xt) ∧ checkTraj 20 e.tr 18 = true) :
    let g₁ := genOfTraj tr₁
    let M_off := (rest.map fun e₂ => 2 * e₂.w * blockM4 18 g₁ (genOfTraj e₂.tr)).sum
    let P_off := (rest.map fun e₂ => 2 * e₂.w * blockP4 18 g₁ (genOfTraj e₂.tr)).sum
    M_off ≤ 72 * rowWOff rest ∧
    P_off ≤ 4 * rowWOff rest ∧
    rowSumOff tr₁ rest ≤ 4 * rowWOff rest * 10000000000000 + 10000000 * P_off + M_off ∧
    ((∀ e₂ ∈ rest, IsDistancePreserving 18 g₁ (genOfTraj e₂.tr)) →
      rowSumOff tr₁ rest = 4 * rowWOff rest * 10000000000000 + 10000000 * P_off + M_off) ∧
    ((∃ e₂ ∈ rest, ¬ IsDistancePreserving 18 g₁ (genOfTraj e₂.tr)) →
      rowSumOff tr₁ rest + 10000000000000 ≤
        4 * rowWOff rest * 10000000000000 + 10000000 * P_off + M_off) := by
  induction rest with
  | nil =>
    refine ⟨by simp [rowWOff], by simp [rowWOff], by simp [rowSumOff, rowWOff],
      fun _ => by simp [rowSumOff, rowWOff], ?_⟩
    rintro ⟨_, he, _⟩; cases he
  | cons e₂ rest' ih =>
    have he₂ := hrest e₂ (List.mem_cons_self ..)
    have hrest' : ∀ e ∈ rest', 0 < e.w ∧ e.rowM < 10000000 ∧
        (∃ xt, e.tr = 21 :: xt) ∧ checkTraj 20 e.tr 18 = true :=
      fun e he => hrest e (List.mem_cons_of_mem _ he)
    obtain ⟨hm_pair, hp_pair, hle_pair, heq_pair, hfail_pair⟩ :=
      scanPair3_decode h1 he₂.2.2.2 hh1 he₂.2.2.1
    obtain ⟨hm_r, hp_r, hle_r, heq_r, hfail_r⟩ := ih hrest'
    set g₁ := genOfTraj tr₁
    set g₂ := genOfTraj e₂.tr
    have hM_mul : 2 * e₂.w * blockM4 18 g₁ g₂ ≤ 72 * (2 * e₂.w) := by
      calc 2 * e₂.w * blockM4 18 g₁ g₂ ≤ 2 * e₂.w * 72 := Nat.mul_le_mul_left _ hm_pair
        _ = 72 * (2 * e₂.w) := by ring
    have hP_mul : 2 * e₂.w * blockP4 18 g₁ g₂ ≤ 4 * (2 * e₂.w) := by
      calc 2 * e₂.w * blockP4 18 g₁ g₂ ≤ 2 * e₂.w * 4 := Nat.mul_le_mul_left _ hp_pair
        _ = 4 * (2 * e₂.w) := by ring
    have hle_mul : 2 * e₂.w * scanPair3 tr₁ e₂.tr ≤
        4 * (2 * e₂.w) * 10000000000000 +
        10000000 * (2 * e₂.w * blockP4 18 g₁ g₂) +
        (2 * e₂.w * blockM4 18 g₁ g₂) := by
      have h1 := Nat.mul_le_mul_left (2 * e₂.w) hle_pair
      linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons, rowWOff]
      change 2 * e₂.w * blockM4 18 g₁ g₂ + _ ≤ 72 * (2 * e₂.w + rowWOff rest')
      linarith
    · simp only [List.map_cons, List.sum_cons, rowWOff]
      change 2 * e₂.w * blockP4 18 g₁ g₂ + _ ≤ 4 * (2 * e₂.w + rowWOff rest')
      linarith
    · simp only [rowSumOff, rowWOff, List.map_cons, List.sum_cons]
      change 2 * e₂.w * scanPair3 tr₁ e₂.tr + rowSumOff tr₁ rest' ≤
        4 * (2 * e₂.w + rowWOff rest') * 10000000000000 +
        10000000 * (2 * e₂.w * blockP4 18 g₁ g₂ + _) +
        (2 * e₂.w * blockM4 18 g₁ g₂ + _)
      linarith
    · intro hall
      have hdp2 := hall e₂ (List.mem_cons_self ..)
      have hdp_r : ∀ e ∈ rest', IsDistancePreserving 18 g₁ (genOfTraj e.tr) :=
        fun e he => hall e (List.mem_cons_of_mem _ he)
      have heq1 := heq_pair hdp2
      have heq2 := heq_r hdp_r
      simp only [rowSumOff, rowWOff, List.map_cons, List.sum_cons]
      change 2 * e₂.w * scanPair3 tr₁ e₂.tr + rowSumOff tr₁ rest' =
        4 * (2 * e₂.w + rowWOff rest') * 10000000000000 +
        10000000 * (2 * e₂.w * blockP4 18 g₁ g₂ + _) +
        (2 * e₂.w * blockM4 18 g₁ g₂ + _)
      rw [heq1, heq2]
      ring
    · rintro ⟨e, he, hne⟩
      simp only [rowSumOff, rowWOff, List.map_cons, List.sum_cons]
      change 2 * e₂.w * scanPair3 tr₁ e₂.tr + rowSumOff tr₁ rest' + 10000000000000 ≤
        4 * (2 * e₂.w + rowWOff rest') * 10000000000000 +
        10000000 * (2 * e₂.w * blockP4 18 g₁ g₂ + _) +
        (2 * e₂.w * blockM4 18 g₁ g₂ + _)
      rcases List.mem_cons.mp he with rfl | hmem
      · have hf := hfail_pair hne
        have hf_mul := Nat.mul_le_mul_left (2 * e.w) hf
        have hstep : 10000000000000 ≤ 2 * e.w * 10000000000000 :=
          Nat.le_mul_of_pos_left _ (by have := he₂.1; omega)
        linarith
      · have hf := hfail_r ⟨e, hmem, hne⟩
        linarith

private lemma checkRow_sound {e₁ : UpperEntry} {rest : List UpperEntry}
    (he₁ : 0 < e₁.w ∧ e₁.rowM < 10000000 ∧ (∃ xt, e₁.tr = 21 :: xt) ∧
      checkTraj 20 e₁.tr 18 = true)
    (hrest : ∀ e ∈ rest, 0 < e.w ∧ e.rowM < 10000000 ∧ (∃ xt, e.tr = 21 :: xt) ∧
      checkTraj 20 e.tr 18 = true)
    (hW : e₁.w + (rest.map fun e => e.w).sum ≤ 10000)
    (hrow : checkRow e₁ rest = true) :
    IsDistancePreserving 18 (genOfTraj e₁.tr) (genOfTraj e₁.tr) ∧
    (∀ e₂ ∈ rest, IsDistancePreserving 18 (genOfTraj e₁.tr) (genOfTraj e₂.tr)) ∧
    e₁.w * blockM4 18 (genOfTraj e₁.tr) (genOfTraj e₁.tr) +
      (rest.map fun e₂ => 2 * e₂.w * blockM4 18 (genOfTraj e₁.tr) (genOfTraj e₂.tr)).sum =
      e₁.rowM ∧
    e₁.w * blockP4 18 (genOfTraj e₁.tr) (genOfTraj e₁.tr) +
      (rest.map fun e₂ => 2 * e₂.w * blockP4 18 (genOfTraj e₁.tr) (genOfTraj e₂.tr)).sum =
      e₁.rowP := by
  simp only [checkRow, Nat.beq_eq] at hrow
  set g₁ := genOfTraj e₁.tr
  set wtot := e₁.w + rowWOff rest
  have hwtot_le : wtot ≤ 20000 := by
    have hrw := rowWOff_eq rest
    dsimp [wtot]; omega
  obtain ⟨hm0, hp0, hle0, heq0, hfail0⟩ := scanPair3_decode he₁.2.2.2 he₁.2.2.2 he₁.2.2.1 he₁.2.2.1
  obtain ⟨hm_r, hp_r, hle_r, heq_r, hfail_r⟩ := rowSumOff_decode he₁.2.2.2 he₁.2.2.1 hrest
  set M_off := (rest.map fun e₂ => 2 * e₂.w * blockM4 18 g₁ (genOfTraj e₂.tr)).sum
  set P_off := (rest.map fun e₂ => 2 * e₂.w * blockP4 18 g₁ (genOfTraj e₂.tr)).sum
  set M_tot := e₁.w * blockM4 18 g₁ g₁ + M_off
  set P_tot := e₁.w * blockP4 18 g₁ g₁ + P_off
  have hM0 : e₁.w * blockM4 18 g₁ g₁ ≤ 72 * e₁.w := by
    calc e₁.w * blockM4 18 g₁ g₁ ≤ e₁.w * 72 := Nat.mul_le_mul_left _ hm0
      _ = 72 * e₁.w := by ring
  have hP0 : e₁.w * blockP4 18 g₁ g₁ ≤ 4 * e₁.w := by
    calc e₁.w * blockP4 18 g₁ g₁ ≤ e₁.w * 4 := Nat.mul_le_mul_left _ hp0
      _ = 4 * e₁.w := by ring
  have hM_tot : M_tot < 10000000 := by
    have : M_tot ≤ 72 * wtot := by dsimp [M_tot, wtot]; linarith
    omega
  have hP_tot : P_tot ≤ 80000 := by
    have : P_tot ≤ 4 * wtot := by dsimp [P_tot, wtot]; linarith
    omega
  have hgot_eq : e₁.w * scanPair3 e₁.tr e₁.tr + rowSumOff e₁.tr rest =
      4 * wtot * 10000000000000 + e₁.rowP * 10000000 + e₁.rowM := by
    simpa [wtot, Nat.add_assoc] using hrow
  have hle0_mul : e₁.w * scanPair3 e₁.tr e₁.tr ≤
      4 * e₁.w * 10000000000000 + 10000000 * (e₁.w * blockP4 18 g₁ g₁) +
      (e₁.w * blockM4 18 g₁ g₁) := by
    have := Nat.mul_le_mul_left e₁.w hle0
    linarith
  have hdp_diag : IsDistancePreserving 18 g₁ g₁ := by
    by_contra hndp
    have hf := Nat.mul_le_mul_left e₁.w (hfail0 hndp)
    have hstep : 10000000000000 ≤ e₁.w * 10000000000000 :=
      Nat.le_mul_of_pos_left _ he₁.1
    have hcontra : e₁.w * scanPair3 e₁.tr e₁.tr + rowSumOff e₁.tr rest + 10000000000000 ≤
        4 * wtot * 10000000000000 + 10000000 * P_tot + M_tot := by
      dsimp [wtot, P_tot, M_tot]; linarith
    omega
  have hdp_rest : ∀ e₂ ∈ rest, IsDistancePreserving 18 g₁ (genOfTraj e₂.tr) := by
    by_contra hnot
    push Not at hnot
    have hf := hfail_r hnot
    have hcontra : e₁.w * scanPair3 e₁.tr e₁.tr + rowSumOff e₁.tr rest + 10000000000000 ≤
        4 * wtot * 10000000000000 + 10000000 * P_tot + M_tot := by
      dsimp [wtot, P_tot, M_tot]; linarith
    omega
  have hdiag_eq := heq0 hdp_diag
  have hoff_eq := heq_r hdp_rest
  have hgot_exact : e₁.w * scanPair3 e₁.tr e₁.tr + rowSumOff e₁.tr rest =
      4 * wtot * 10000000000000 + 10000000 * P_tot + M_tot := by
    rw [hdiag_eq, hoff_eq]
    dsimp [wtot, P_tot, M_tot]
    ring
  have hrowM_lt : e₁.rowM < 10000000 := he₁.2.1
  refine ⟨hdp_diag, hdp_rest, ?_, ?_⟩
  · omega
  · omega

private lemma list_sum_map_mul_left (c : Nat) (L : List UpperEntry) (f : UpperEntry → Nat) :
    (L.map fun e => c * f e).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a rest ih => simp [ih, Nat.mul_add]

private lemma list_sum_map_add (L : List UpperEntry) (f g : UpperEntry → Nat) :
    (L.map fun e => f e + g e).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a rest ih => simp [ih]; omega

private lemma checkRowsCount_sound {L : List UpperEntry}
    (hE : ∀ e ∈ L, 0 < e.w ∧ e.rowM < 10000000 ∧ (∃ xt, e.tr = 21 :: xt) ∧
      checkTraj 20 e.tr 18 = true)
    (hW : (L.map fun e => e.w).sum ≤ 10000)
    (hR : checkRowsCount L.length L = true) :
    (∀ e₁ ∈ L, ∀ e₂ ∈ L, IsDistancePreserving 18 (genOfTraj e₁.tr) (genOfTraj e₂.tr)) ∧
    (L.map fun e₁ =>
      (L.map fun e₂ => e₁.w * e₂.w * blockM4 18 (genOfTraj e₁.tr) (genOfTraj e₂.tr)).sum).sum =
      (L.map fun e => e.w * e.rowM).sum ∧
    (L.map fun e₁ =>
      (L.map fun e₂ => e₁.w * e₂.w * blockP4 18 (genOfTraj e₁.tr) (genOfTraj e₂.tr)).sum).sum =
      (L.map fun e => e.w * e.rowP).sum := by
  induction L with
  | nil =>
    exact ⟨(fun _ he => by cases he), rfl, rfl⟩
  | cons e rest ih =>
    simp only [List.length_cons, checkRowsCount] at hR
    cases hrow : checkRow e rest with
    | false => rw [hrow] at hR; cases hR
    | true =>
      rw [hrow] at hR
      have he := hE e (List.mem_cons_self ..)
      have hrestE : ∀ x ∈ rest, 0 < x.w ∧ x.rowM < 10000000 ∧ (∃ xt, x.tr = 21 :: xt) ∧
          checkTraj 20 x.tr 18 = true :=
        fun x hx => hE x (List.mem_cons_of_mem _ hx)
      have hW_cons : e.w + (rest.map fun x => x.w).sum ≤ 10000 := by
        simpa [List.map_cons, List.sum_cons] using hW
      have hW_rest : (rest.map fun x => x.w).sum ≤ 10000 := by omega
      obtain ⟨hdp_diag, hdp_row, hrowM, hrowP⟩ := checkRow_sound he hrestE hW_cons hrow
      obtain ⟨hdp_rest, hrestM, hrestP⟩ := ih hrestE hW_rest hR
      refine ⟨?_, ?_, ?_⟩
      · intro e₁ h1 e₂ h2
        rcases List.mem_cons.mp h1 with rfl | h1' <;>
          rcases List.mem_cons.mp h2 with rfl | h2'
        · exact hdp_diag
        · exact hdp_row e₂ h2'
        · exact (hdp_row e₁ h1').symm
        · exact hdp_rest e₁ h1' e₂ h2'
      · have hcrossM :
            (rest.map fun e₁ => e₁.w * e.w * blockM4 18 (genOfTraj e₁.tr) (genOfTraj e.tr)).sum =
            (rest.map fun e₂ => e.w * e₂.w * blockM4 18 (genOfTraj e.tr) (genOfTraj e₂.tr)).sum := by
          congr 1
          refine List.map_congr_left fun x _ => ?_
          rw [blockM4_comm 18 (genOfTraj x.tr) (genOfTraj e.tr), Nat.mul_comm x.w e.w]
        have hdblM :
            e.w * (rest.map fun e₂ => 2 * e₂.w * blockM4 18 (genOfTraj e.tr) (genOfTraj e₂.tr)).sum =
            (rest.map fun e₂ => e.w * e₂.w * blockM4 18 (genOfTraj e.tr) (genOfTraj e₂.tr)).sum +
            (rest.map fun e₂ => e.w * e₂.w * blockM4 18 (genOfTraj e.tr) (genOfTraj e₂.tr)).sum := by
          rw [← list_sum_map_mul_left, ← list_sum_map_add]
          congr 1
          refine List.map_congr_left fun x _ => ?_
          ring
        simp only [List.map_cons, List.sum_cons]
        rw [list_sum_map_add, hcrossM, hrestM, ← hrowM, Nat.mul_add, hdblM]
        ring
      · have hcrossP :
            (rest.map fun e₁ => e₁.w * e.w * blockP4 18 (genOfTraj e₁.tr) (genOfTraj e.tr)).sum =
            (rest.map fun e₂ => e.w * e₂.w * blockP4 18 (genOfTraj e.tr) (genOfTraj e₂.tr)).sum := by
          congr 1
          refine List.map_congr_left fun x _ => ?_
          rw [blockP4_comm 18 (genOfTraj x.tr) (genOfTraj e.tr), Nat.mul_comm x.w e.w]
        have hdblP :
            e.w * (rest.map fun e₂ => 2 * e₂.w * blockP4 18 (genOfTraj e.tr) (genOfTraj e₂.tr)).sum =
            (rest.map fun e₂ => e.w * e₂.w * blockP4 18 (genOfTraj e.tr) (genOfTraj e₂.tr)).sum +
            (rest.map fun e₂ => e.w * e₂.w * blockP4 18 (genOfTraj e.tr) (genOfTraj e₂.tr)).sum := by
          rw [← list_sum_map_mul_left, ← list_sum_map_add]
          congr 1
          refine List.map_congr_left fun x _ => ?_
          ring
        simp only [List.map_cons, List.sum_cons]
        rw [list_sum_map_add, hcrossP, hrestP, ← hrowP, Nat.mul_add, hdblP]
        ring

private lemma list_map_sum_eq_fin_sum {α : Type*} (L : List α) (f : α → Nat) :
    (L.map f).sum = ∑ i : Fin L.length, f (L[i]) := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.map_cons, List.sum_cons]
    change f a + (rest.map f).sum = ∑ i : Fin (rest.length + 1), f ((a :: rest)[i])
    rw [Fin.sum_univ_succ, ih]
    rfl

private theorem upperCert_bound_list (L : List UpperEntry)
    (hentries : checkEntries L = true)
    (hrows : checkRowsCount L.length L = true)
    (hW : (L.map fun e => e.w).sum = 10000)
    (hM : (L.map fun e => e.w * e.rowM).sum = 1697999546)
    (hP : (L.map fun e => e.w * e.rowP).sum = 894828) :
    symmetricRendezvousValue ≤ ENNReal.ofReal (425452 / 100000) := by
  let gens : Fin L.length → Fin 18 → Bool := fun i => genOfTraj (L[i]).tr
  let w : Fin L.length → ℕ := fun i => (L[i]).w
  have hE := checkEntries_mem hentries
  obtain ⟨hdp_list, hM_list, hP_list⟩ := checkRowsCount_sound hE (by omega) hrows
  have hD_eq : (∑ i : Fin L.length, w i) = 10000 := by
    rw [← list_map_sum_eq_fin_sum L (fun e => e.w)]
    exact hW
  have hM_eq : (∑ i : Fin L.length, ∑ j : Fin L.length,
      w i * w j * blockM4 18 (gens i) (gens j)) = 1697999546 := by
    have h1 : (∑ i : Fin L.length, ∑ j : Fin L.length,
        w i * w j * blockM4 18 (gens i) (gens j)) =
        (L.map fun e₁ =>
          (L.map fun e₂ =>
            e₁.w * e₂.w * blockM4 18 (genOfTraj e₁.tr) (genOfTraj e₂.tr)).sum).sum := by
      rw [list_map_sum_eq_fin_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (list_map_sum_eq_fin_sum L
        (fun e₂ => L[i].w * e₂.w * blockM4 18 (genOfTraj L[i].tr) (genOfTraj e₂.tr))).symm
    rw [h1, hM_list]
    exact hM
  have hP_eq : (∑ i : Fin L.length, ∑ j : Fin L.length,
      w i * w j * blockP4 18 (gens i) (gens j)) = 894828 := by
    have h1 : (∑ i : Fin L.length, ∑ j : Fin L.length,
        w i * w j * blockP4 18 (gens i) (gens j)) =
        (L.map fun e₁ =>
          (L.map fun e₂ =>
            e₁.w * e₂.w * blockP4 18 (genOfTraj e₁.tr) (genOfTraj e₂.tr)).sum).sum := by
      rw [list_map_sum_eq_fin_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (list_map_sum_eq_fin_sum L
        (fun e₂ => L[i].w * e₂.w * blockP4 18 (genOfTraj L[i].tr) (genOfTraj e₂.tr))).symm
    rw [h1, hP_list]
    exact hP
  have hdp : ∀ i j : Fin L.length, IsDistancePreserving 18 (gens i) (gens j) :=
    fun i j => hdp_list (L[i]) (List.getElem_mem ..) (L[j]) (List.getElem_mem ..)
  have hD_pos : 0 < ∑ i : Fin L.length, w i := by omega
  have hP_lt : ∑ i : Fin L.length, ∑ j : Fin L.length,
      w i * w j * blockP4 18 (gens i) (gens j) <
      4 * (∑ i : Fin L.length, w i) ^ 2 := by
    rw [hP_eq, hD_eq]; norm_num
  have hmarkov := symmetricRendezvousValue_le_markov (by decide : 0 < 18) gens w hD_pos hdp hP_lt
  rw [hM_eq, hP_eq, hD_eq] at hmarkov
  refine le_trans hmarkov ?_
  apply ENNReal.ofReal_le_ofReal
  norm_num

/-! ## Combining the 12 Dyadic-Prefix Shards and Proving the World-Record Upper Bound -/

private theorem upperCert_allRows : checkRowsCount upperEntries.length upperEntries = true := by
  have h_MMMPPM : checkRowsRange 0 26 = true :=
    checkRowsRange_add 0 8 18 upperCert_prefix_MMMM upperCert_prefix_MMMPPM
  have h_MMMPPPM : checkRowsRange 0 54 = true :=
    checkRowsRange_add 0 26 28 h_MMMPPM upperCert_prefix_MMMPPPM
  have h_MMMPPPP : checkRowsRange 0 73 = true :=
    checkRowsRange_add 0 54 19 h_MMMPPPM upperCert_prefix_MMMPPPP
  have h_MMPMM : checkRowsRange 0 101 = true :=
    checkRowsRange_add 0 73 28 h_MMMPPPP upperCert_prefix_MMPMM
  have h_MMPMPMM : checkRowsRange 0 112 = true :=
    checkRowsRange_add 0 101 11 h_MMPMM upperCert_prefix_MMPMPMM
  have h_MMPMPMP : checkRowsRange 0 141 = true :=
    checkRowsRange_add 0 112 29 h_MMPMPMM upperCert_prefix_MMPMPMP
  have h_MMPMPP : checkRowsRange 0 161 = true :=
    checkRowsRange_add 0 141 20 h_MMPMPMP upperCert_prefix_MMPMPP
  have h_MMPP : checkRowsRange 0 209 = true :=
    checkRowsRange_add 0 161 48 h_MMPMPP upperCert_prefix_MMPP
  have h_MPMMM : checkRowsRange 0 267 = true :=
    checkRowsRange_add 0 209 58 h_MMPP upperCert_prefix_MPMMM
  have h_MPMMP : checkRowsRange 0 300 = true :=
    checkRowsRange_add 0 267 33 h_MPMMM upperCert_prefix_MPMMP
  have h_PMMM : checkRowsRange 0 372 = true :=
    checkRowsRange_add 0 300 72 h_MPMMP upperCert_prefix_PMMM
  rw [upperEntries_length]
  simpa [checkRowsRange] using h_PMMM

/-- World-record upper bound on Alpern's symmetric rendezvous value on the line:
`R^s ≤ 4.25452` (beating Han–Du–Vera–Zuluaga 2008's `4.2574` by `0.00288`),
certified via an exact `n = 18` distance-preserving clique of 372 generators (`D = 10000`,
exact expected meeting time `1697999546 / 399105172 ≈ 4.25451652`). -/
theorem symmetricRendezvousValue_le :
    symmetricRendezvousValue ≤ ENNReal.ofReal (425452 / 100000) :=
  upperCert_bound_list upperEntries upperEntries_entries upperCert_allRows
    upperEntries_totalWeight upperEntries_totalNumM upperEntries_totalNumP

end AlpernRendezvous
