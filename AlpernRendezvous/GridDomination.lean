module

public import AlpernRendezvous.Defs
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Rat.Denumerable

/-!
# Grid Domination Theorem on the Directed Line (Han–Du–Vera–Zuluaga 2008, Theorem 1)

This file proves that every continuous unit-speed strategy `s : PureStrategy` can be
Borel-measurably projected to an integer-turn grid strategy `gridProject s : GridSeq` such that
for all `s₁ s₂ : PureStrategy`,

* `orientedMeetingTime 1 1 (gridToPure (gridProject s₁)) (gridToPure (gridProject s₂))
    ≤ orientedMeetingTime 1 1 s₁ s₂`,
* `dirMeetingTime (gridToPure (gridProject s₁)) (gridToPure (gridProject s₂))
    ≤ dirMeetingTime s₁ s₂`, and hence
* `directedRendezvousValue` equals the infimum of `dirExpectedTime` over probability measures
  supported on `GridSeq`.

The proof uses diagonal coordinates `u(t) = (t + s(t)) / 2` and `v(t) = (t - s(t)) / 2`, which
are continuous, nonnegative, and monotone with `u(t) + v(t) = t`. Defining
`diagA s k = sSup { ⌊u(t)⌋₊ | ⌊u(t)⌋₊ + ⌊v(t)⌋₊ ≤ k }` gives a 0/1-incrementing integer
sequence whose associated grid path satisfies `gridIntPos (gridProject s) k = 2 * diagA s k - k`,
matches `⌊u(t₀)⌋₊` at `k₀ = ⌊u(t₀)⌋₊ + ⌊v(t₀)⌋₊`, and admits a countable-union Borel
characterization over nonnegative rationals.
-/

set_option autoImplicit false

@[expose] public section

open scoped ENNReal NNReal
open MeasureTheory

namespace AlpernRendezvous

section DiagonalCoords

/-- Forward diagonal coordinate `u(t) = (t + s(t)) / 2`. -/
noncomputable def diagU (s : PureStrategy) (t : NNReal) : ℝ :=
  ((t : ℝ) + s.pos t) / 2

/-- Backward diagonal coordinate `v(t) = (t - s(t)) / 2`. -/
noncomputable def diagV (s : PureStrategy) (t : NNReal) : ℝ :=
  ((t : ℝ) - s.pos t) / 2

@[simp] lemma diagU_zero (s : PureStrategy) : diagU s 0 = 0 := by
  simp [diagU, s.pos_zero]

@[simp] lemma diagV_zero (s : PureStrategy) : diagV s 0 = 0 := by
  simp [diagV, s.pos_zero]

lemma diagU_add_diagV (s : PureStrategy) (t : NNReal) :
    diagU s t + diagV s t = (t : ℝ) := by
  unfold diagU diagV; ring

lemma diagU_nonneg (s : PureStrategy) (t : NNReal) : 0 ≤ diagU s t := by
  unfold diagU
  have h := (abs_le.mp (s.abs_pos_le t)).1
  linarith

lemma diagV_nonneg (s : PureStrategy) (t : NNReal) : 0 ≤ diagV s t := by
  unfold diagV
  have h := (abs_le.mp (s.abs_pos_le t)).2
  linarith

lemma monotone_diagU (s : PureStrategy) : Monotone (diagU s) := by
  intro t₁ t₂ hle
  unfold diagU
  have hdist := s.dist_pos_le t₂ t₁
  have ht : (t₁ : ℝ) ≤ (t₂ : ℝ) := hle
  rw [abs_of_nonneg (sub_nonneg.mpr ht)] at hdist
  have h1 := (abs_le.mp hdist).1
  linarith

lemma monotone_diagV (s : PureStrategy) : Monotone (diagV s) := by
  intro t₁ t₂ hle
  unfold diagV
  have hdist := s.dist_pos_le t₂ t₁
  have ht : (t₁ : ℝ) ≤ (t₂ : ℝ) := hle
  rw [abs_of_nonneg (sub_nonneg.mpr ht)] at hdist
  have h2 := (abs_le.mp hdist).2
  linarith

lemma diagV_sub_le (s : PureStrategy) {t₁ t₂ : NNReal} (hle : t₁ ≤ t₂) :
    diagV s t₂ - diagV s t₁ ≤ (t₂ : ℝ) - (t₁ : ℝ) := by
  unfold diagV
  have hdist := s.dist_pos_le t₂ t₁
  have ht : (t₁ : ℝ) ≤ (t₂ : ℝ) := hle
  rw [abs_of_nonneg (sub_nonneg.mpr ht)] at hdist
  have h1 := (abs_le.mp hdist).1
  linarith

lemma continuous_diagU (s : PureStrategy) : Continuous (diagU s) :=
  (NNReal.continuous_coe.add s.continuous_pos).div_const 2

lemma measurable_diagU_eval (t : NNReal) : Measurable (fun s : PureStrategy => diagU s t) :=
  (measurable_const.add (PureStrategy.measurable_eval t)).div_const 2

lemma measurable_diagV_eval (t : NNReal) : Measurable (fun s : PureStrategy => diagV s t) :=
  (measurable_const.sub (PureStrategy.measurable_eval t)).div_const 2

end DiagonalCoords

section GridProjection

/-- Set of achievable forward-diagonal floor values at total grid step budget `k`. -/
def diagASet (s : PureStrategy) (k : ℕ) : Set ℕ :=
  { a : ℕ | ∃ t : NNReal, a = ⌊diagU s t⌋₊ ∧ ⌊diagU s t⌋₊ + ⌊diagV s t⌋₊ ≤ k }

lemma diagASet_nonempty (s : PureStrategy) (k : ℕ) : (diagASet s k).Nonempty :=
  ⟨0, 0, by simp, by simp⟩

lemma diagASet_bddAbove (s : PureStrategy) (k : ℕ) : BddAbove (diagASet s k) :=
  ⟨k, by rintro a ⟨t, rfl, hle⟩; omega⟩

/-- Cumulative number of `+1` steps taken by `gridProject s` among its first `k` steps. -/
noncomputable def diagA (s : PureStrategy) (k : ℕ) : ℕ :=
  sSup (diagASet s k)

lemma diagA_mem (s : PureStrategy) (k : ℕ) : diagA s k ∈ diagASet s k :=
  Nat.sSup_mem (diagASet_nonempty s k) (diagASet_bddAbove s k)

lemma diagA_le (s : PureStrategy) (k : ℕ) : diagA s k ≤ k := by
  obtain ⟨t, h1, h2⟩ := diagA_mem s k
  omega

@[simp] lemma diagA_zero (s : PureStrategy) : diagA s 0 = 0 :=
  Nat.eq_zero_of_le_zero (diagA_le s 0)

lemma diagA_mono_step (s : PureStrategy) (k : ℕ) : diagA s k ≤ diagA s (k + 1) := by
  refine csSup_le_csSup (diagASet_bddAbove s (k + 1)) (diagASet_nonempty s k) ?_
  rintro a ⟨t, ha, hle⟩
  exact ⟨t, ha, Nat.le_succ_of_le hle⟩

lemma diagA_succ_le (s : PureStrategy) (k : ℕ) : diagA s (k + 1) ≤ diagA s k + 1 := by
  set a := diagA s (k + 1)
  obtain ⟨t, ha, hle⟩ := diagA_mem s (k + 1)
  change a = ⌊diagU s t⌋₊ at ha
  by_cases ha0 : a = 0
  · omega
  · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
    let y : ℝ := (a : ℝ) - 1 / 2
    have hy_lo : diagU s 0 ≤ y := by
      rw [diagU_zero]
      have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
      dsimp [y]; linarith
    have hy_hi : y ≤ diagU s t := by
      have hfl : (a : ℝ) ≤ diagU s t := by
        rw [ha]; exact Nat.floor_le (diagU_nonneg s t)
      dsimp [y]; linarith
    have hmem_Icc : y ∈ Set.Icc (diagU s 0) (diagU s t) := ⟨hy_lo, hy_hi⟩
    obtain ⟨t', ht'_Icc, ht'_eq⟩ :=
      intermediate_value_Icc zero_le (continuous_diagU s).continuousOn hmem_Icc
    have hfl_u : ⌊diagU s t'⌋₊ = a - 1 := by
      rw [Nat.floor_eq_iff (diagU_nonneg s t'), ht'_eq]
      have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
        rw [Nat.cast_sub ha1, Nat.cast_one]
      rw [hcast]
      dsimp [y]
      constructor <;> linarith
    have hfl_v : ⌊diagV s t'⌋₊ ≤ ⌊diagV s t⌋₊ :=
      Nat.floor_mono (monotone_diagV s ht'_Icc.2)
    have hmem : a - 1 ∈ diagASet s k :=
      ⟨t', hfl_u.symm, by omega⟩
    have hle_sup : a - 1 ≤ diagA s k :=
      le_csSup (diagASet_bddAbove s k) hmem
    omega

lemma diagA_exact (s : PureStrategy) (t₀ : NNReal) :
    diagA s (⌊diagU s t₀⌋₊ + ⌊diagV s t₀⌋₊) = ⌊diagU s t₀⌋₊ := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (diagASet_nonempty s _) ?_
    rintro a ⟨t, rfl, hle⟩
    rcases le_total t t₀ with ht | ht
    · exact Nat.floor_mono (monotone_diagU s ht)
    · have hv : ⌊diagV s t₀⌋₊ ≤ ⌊diagV s t⌋₊ := Nat.floor_mono (monotone_diagV s ht)
      omega
  · exact le_csSup (diagASet_bddAbove s _) ⟨t₀, rfl, le_rfl⟩

lemma le_diagA_iff_exists_rat (s : PureStrategy) {k m : ℕ} (hmk : m ≤ k) :
    m ≤ diagA s k ↔
      ∃ q : {q : ℚ // 0 ≤ q},
        (m : ℝ) ≤ diagU s ⟨(q.1 : ℝ), by exact_mod_cast q.2⟩ ∧
        diagV s ⟨(q.1 : ℝ), by exact_mod_cast q.2⟩ < ((k + 1 - m : ℕ) : ℝ) := by
  constructor
  · intro hm
    obtain ⟨t, hfl_eq, hsum_le⟩ := diagA_mem s k
    have hm_u : (m : ℝ) ≤ diagU s t := by
      have hm_fl : (m : ℝ) ≤ (⌊diagU s t⌋₊ : ℝ) := by exact_mod_cast (hfl_eq ▸ hm)
      exact le_trans hm_fl (Nat.floor_le (diagU_nonneg s t))
    have hv_lt : diagV s t < ((k + 1 - m : ℕ) : ℝ) := by
      have hv_fl : ⌊diagV s t⌋₊ + 1 ≤ k + 1 - m := by omega
      have hv_fl' : (⌊diagV s t⌋₊ : ℝ) + 1 ≤ ((k + 1 - m : ℕ) : ℝ) := by exact_mod_cast hv_fl
      exact lt_of_lt_of_le (Nat.lt_floor_add_one (diagV s t)) hv_fl'
    let δ : ℝ := ((k + 1 - m : ℕ) : ℝ) - diagV s t
    have hδ : 0 < δ := sub_pos.mpr hv_lt
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ) + δ by linarith)
    have hq_nn : (0 : ℚ) ≤ q := by
      have : (0 : ℝ) ≤ (q : ℝ) := le_trans t.coe_nonneg (le_of_lt hq_lo)
      exact_mod_cast this
    let tq : NNReal := ⟨(q : ℝ), by exact_mod_cast hq_nn⟩
    have ht_le : t ≤ tq := le_of_lt hq_lo
    refine ⟨⟨q, hq_nn⟩, le_trans hm_u (monotone_diagU s ht_le), ?_⟩
    have hv_step : diagV s tq - diagV s t ≤ (tq : ℝ) - (t : ℝ) := diagV_sub_le s ht_le
    have htq_lt : (tq : ℝ) - (t : ℝ) < δ := by
      change (q : ℝ) - (t : ℝ) < δ
      linarith
    dsimp [δ] at htq_lt
    linarith
  · rintro ⟨q, hu, hv⟩
    let tq : NNReal := ⟨(q.1 : ℝ), by exact_mod_cast q.2⟩
    have hmem_Icc : (m : ℝ) ∈ Set.Icc (diagU s 0) (diagU s tq) := by
      rw [diagU_zero]
      exact ⟨Nat.cast_nonneg m, hu⟩
    obtain ⟨t, ht_Icc, ht_eq⟩ :=
      intermediate_value_Icc zero_le (continuous_diagU s).continuousOn hmem_Icc
    have hfl_u : ⌊diagU s t⌋₊ = m := by
      rw [ht_eq, Nat.floor_natCast]
    have hv_t : diagV s t < ((k + 1 - m : ℕ) : ℝ) :=
      lt_of_le_of_lt (monotone_diagV s ht_Icc.2) hv
    have hfl_v : ⌊diagV s t⌋₊ < k + 1 - m :=
      (Nat.floor_lt (diagV_nonneg s t)).mpr hv_t
    have hmem : m ∈ diagASet s k := ⟨t, hfl_u.symm, by omega⟩
    exact le_csSup (diagASet_bddAbove s k) hmem

lemma measurableSet_le_diagA (k m : ℕ) :
    MeasurableSet {s : PureStrategy | m ≤ diagA s k} := by
  by_cases hmk : m ≤ k
  · have heq : {s : PureStrategy | m ≤ diagA s k} =
        ⋃ q : {q : ℚ // 0 ≤ q},
          ({s : PureStrategy | (m : ℝ) ≤ diagU s ⟨(q.1 : ℝ), by exact_mod_cast q.2⟩} ∩
           {s : PureStrategy |
             diagV s ⟨(q.1 : ℝ), by exact_mod_cast q.2⟩ < ((k + 1 - m : ℕ) : ℝ)}) := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      exact le_diagA_iff_exists_rat s hmk
    rw [heq]
    refine MeasurableSet.iUnion fun q => ?_
    let tq : NNReal := ⟨(q.1 : ℝ), by exact_mod_cast q.2⟩
    exact (measurableSet_le measurable_const (measurable_diagU_eval tq)).inter
      (measurableSet_lt (measurable_diagV_eval tq) measurable_const)
  · have hempty : {s : PureStrategy | m ≤ diagA s k} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have := diagA_le s k
      omega
    rw [hempty]
    exact MeasurableSet.empty

lemma measurableSet_diagA_eq (k m : ℕ) :
    MeasurableSet {s : PureStrategy | diagA s k = m} := by
  have heq : {s : PureStrategy | diagA s k = m} =
      {s : PureStrategy | m ≤ diagA s k} \ {s : PureStrategy | m + 1 ≤ diagA s k} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
    omega
  rw [heq]
  exact (measurableSet_le_diagA k m).diff (measurableSet_le_diagA k (m + 1))

lemma measurable_diagA (k : ℕ) : Measurable (fun s : PureStrategy => diagA s k) := by
  intro S _
  have heq : (fun s : PureStrategy => diagA s k) ⁻¹' S =
      ⋃ m ∈ S, {s : PureStrategy | diagA s k = m} := by
    ext s
    simp
  rw [heq]
  exact MeasurableSet.biUnion S.to_countable fun m _ => measurableSet_diagA_eq k m

/-- Borel-measurable projection of any continuous pure strategy onto a grid strategy
(Han–Du–Vera–Zuluaga 2008, Theorem 1). -/
noncomputable def gridProject (s : PureStrategy) : GridSeq :=
  fun k => decide (diagA s (k + 1) = diagA s k + 1)

lemma measurable_gridProject : Measurable gridProject := by
  rw [measurable_pi_iff]
  intro k S _
  have htrue : MeasurableSet {s : PureStrategy | gridProject s k = true} := by
    have heq : {s : PureStrategy | gridProject s k = true} =
        ⋃ m : ℕ, ({s : PureStrategy | diagA s k = m} ∩
                  {s : PureStrategy | diagA s (k + 1) = m + 1}) := by
      ext s
      simp only [gridProject, decide_eq_true_eq, Set.mem_ofPred_eq, Set.mem_iUnion,
        Set.mem_inter_iff]
      constructor
      · intro h; exact ⟨diagA s k, rfl, h⟩
      · rintro ⟨m, rfl, h⟩; exact h
    rw [heq]
    exact MeasurableSet.iUnion fun m =>
      (measurableSet_diagA_eq k m).inter (measurableSet_diagA_eq (k + 1) (m + 1))
  have hfalse : MeasurableSet {s : PureStrategy | gridProject s k = false} := by
    have heq : {s : PureStrategy | gridProject s k = false} =
        {s : PureStrategy | gridProject s k = true}ᶜ := by
      ext s
      cases h : gridProject s k <;> simp [h]
    rw [heq]
    exact htrue.compl
  have hpre : (fun s : PureStrategy => gridProject s k) ⁻¹' S =
      ⋃ b ∈ S, {s : PureStrategy | gridProject s k = b} := by
    ext s
    simp
  rw [hpre]
  refine MeasurableSet.biUnion S.to_countable fun b _ => ?_
  cases b
  · exact hfalse
  · exact htrue

lemma gridIntPos_gridProject (s : PureStrategy) (k : ℕ) :
    gridIntPos (gridProject s) k = 2 * (diagA s k : ℤ) - (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [gridIntPos_succ, ih]
    have hlo := diagA_mono_step s k
    have hhi := diagA_succ_le s k
    dsimp [gridProject]
    by_cases hstep : diagA s (k + 1) = diagA s k + 1
    · simp only [hstep, decide_true, stepInt, ite_true]
      push_cast; ring
    · have heq : diagA s (k + 1) = diagA s k := by omega
      rw [decide_eq_false hstep, heq]
      simp only [stepInt, Bool.false_eq_true, ↓reduceIte]
      ring

/-- Pointwise domination of oriented meeting times under `gridProject`
(Han–Du–Vera–Zuluaga 2008, Theorem 1). -/
theorem orientedMeetingTime_gridProject_le (s₁ s₂ : PureStrategy) :
    orientedMeetingTime 1 1 (gridToPure (gridProject s₁)) (gridToPure (gridProject s₂)) ≤
      orientedMeetingTime 1 1 s₁ s₂ := by
  refine le_sInf ?_
  rintro t ⟨r, rfl, hmeet⟩
  have hpos : s₁.pos r = 2 + s₂.pos r := by linarith
  have hu : diagU s₁ r = diagU s₂ r + 1 := by
    unfold diagU; linarith
  have hv : diagV s₂ r = diagV s₁ r + 1 := by
    unfold diagV; linarith
  have hfl_u : ⌊diagU s₁ r⌋₊ = ⌊diagU s₂ r⌋₊ + 1 := by
    rw [hu, Nat.floor_add_one (diagU_nonneg s₂ r)]
  have hfl_v : ⌊diagV s₂ r⌋₊ = ⌊diagV s₁ r⌋₊ + 1 := by
    rw [hv, Nat.floor_add_one (diagV_nonneg s₁ r)]
  set k₀ : ℕ := ⌊diagU s₁ r⌋₊ + ⌊diagV s₁ r⌋₊
  have hk₀_eq : k₀ = ⌊diagU s₂ r⌋₊ + ⌊diagV s₂ r⌋₊ := by omega
  have hA₁ : diagA s₁ k₀ = ⌊diagU s₁ r⌋₊ := diagA_exact s₁ r
  have hA₂ : diagA s₂ k₀ = ⌊diagU s₂ r⌋₊ := by
    rw [hk₀_eq]; exact diagA_exact s₂ r
  have hgrid_meet :
      gridIntPos (gridProject s₁) k₀ = 2 + gridIntPos (gridProject s₂) k₀ := by
    rw [gridIntPos_gridProject, gridIntPos_gridProject, hA₁, hA₂, hfl_u]
    push_cast; ring
  have hpure_meet :
      1 * (gridToPure (gridProject s₁)).pos (k₀ : NNReal) =
        2 + 1 * (gridToPure (gridProject s₂)).pos (k₀ : NNReal) := by
    rw [gridToPure_nat, gridToPure_nat]
    exact_mod_cast (show (1 : ℤ) * gridIntPos (gridProject s₁) k₀ =
      2 + 1 * gridIntPos (gridProject s₂) k₀ by omega)
  have hk₀_le_r : (k₀ : NNReal) ≤ r := by
    change (k₀ : ℝ) ≤ (r : ℝ)
    have h1 : (⌊diagU s₁ r⌋₊ : ℝ) ≤ diagU s₁ r := Nat.floor_le (diagU_nonneg s₁ r)
    have h2 : (⌊diagV s₁ r⌋₊ : ℝ) ≤ diagV s₁ r := Nat.floor_le (diagV_nonneg s₁ r)
    have hsum : diagU s₁ r + diagV s₁ r = (r : ℝ) := diagU_add_diagV s₁ r
    have hk₀_cast : (k₀ : ℝ) = (⌊diagU s₁ r⌋₊ : ℝ) + (⌊diagV s₁ r⌋₊ : ℝ) := by
      dsimp [k₀]; push_cast; rfl
    linarith
  exact le_trans (orientedMeetingTime_le_of_eq hpure_meet) (ENNReal.coe_le_coe.mpr hk₀_le_r)

/-- Pointwise domination of directed-line meeting times under `gridProject`. -/
theorem dirMeetingTime_gridProject_le (s₁ s₂ : PureStrategy) :
    dirMeetingTime (gridToPure (gridProject s₁)) (gridToPure (gridProject s₂)) ≤
      dirMeetingTime s₁ s₂ := by
  unfold dirMeetingTime
  exact ENNReal.div_le_div_right
    (add_le_add (orientedMeetingTime_gridProject_le s₁ s₂)
      (orientedMeetingTime_gridProject_le s₂ s₁)) 2

/-- Directed-line rendezvous value equals the infimum of expected meeting time over
probability measures on `GridSeq` (Han–Du–Vera–Zuluaga 2008, Theorem 1). -/
theorem directedRendezvousValue_eq_gridInf :
    directedRendezvousValue =
      ⨅ (μ : Measure GridSeq) (_ : IsProbabilityMeasure μ),
        dirExpectedTime ⟨μ.map gridToPure, inferInstance⟩ := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun μ => le_iInf fun _ => ?_
    exact iInf_le (fun x : MixedStrategy => dirExpectedTime x)
      ⟨μ.map gridToPure, inferInstance⟩
  · refine le_iInf fun x => ?_
    let μ : Measure GridSeq := x.measure.map gridProject
    have hμ : IsProbabilityMeasure μ := inferInstance
    refine le_trans (iInf₂_le μ hμ) ?_
    unfold dirExpectedTime
    let f : PureStrategy → PureStrategy := gridToPure ∘ gridProject
    have hf : Measurable f := measurable_gridToPure.comp measurable_gridProject
    have hmap_eq : μ.map gridToPure = x.measure.map f :=
      Measure.map_map measurable_gridToPure measurable_gridProject
    change ∫⁻ p, dirMeetingTime p.1 p.2 ∂((μ.map gridToPure).prod (μ.map gridToPure)) ≤
      ∫⁻ p, dirMeetingTime p.1 p.2 ∂(x.measure.prod x.measure)
    rw [hmap_eq]
    have : IsProbabilityMeasure (x.measure.map f) := inferInstance
    rw [lintegral_prod _ measurable_dirMeetingTime.aemeasurable]
    rw [lintegral_prod _ measurable_dirMeetingTime.aemeasurable]
    have hinner : ∀ s₁ : PureStrategy,
        ∫⁻ s₂, dirMeetingTime s₁ s₂ ∂(x.measure.map f) =
          ∫⁻ s₂, dirMeetingTime s₁ (f s₂) ∂x.measure := fun s₁ =>
      lintegral_map
        (measurable_dirMeetingTime.comp (Measurable.prodMk measurable_const measurable_id)) hf
    simp_rw [hinner]
    have houter_meas : Measurable (fun s₁ : PureStrategy =>
        ∫⁻ s₂, dirMeetingTime s₁ (f s₂) ∂x.measure) :=
      (measurable_dirMeetingTime.comp
        (measurable_fst.prodMk (hf.comp measurable_snd))).lintegral_prod_right'
    rw [lintegral_map houter_meas hf]
    refine lintegral_mono fun s₁ => lintegral_mono fun s₂ => ?_
    exact dirMeetingTime_gridProject_le s₁ s₂

end GridProjection

end AlpernRendezvous
