module

public import AlpernRendezvous.ChallengeDefs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Bases
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Definitions for Alpern's Symmetric Rendezvous Search Problem on the Line

This file defines the exact continuous-time formulation of Alpern's symmetric rendezvous search
problem on the undirected and directed real line with initial distance `2` (Alpern 1995;
Han, Du, Vera, and Zuluaga, *Operations Research* 56(3), 2008, §2 and §3.2):

* `PureStrategy`: the space `𝒮 = { s : ℝ≥0 → ℝ | s 0 = 0 ∧ LipschitzWith 1 s }` of unit-speed
  continuous paths starting at the origin, equipped with the topology of pointwise convergence
  (which agrees with uniform convergence on compact sets on this 1-Lipschitz family and is
  second-countable) and its Borel `σ`-algebra.
* `MixedStrategy`: a Borel probability measure on `PureStrategy`.
* `orientedMeetingTime δ₁ δ₂ s₁ s₂`: the first meeting time
  `t^{δ₁ δ₂}(s₁, s₂) = inf { t ≥ 0 | δ₁ s₁(t) = 2 + δ₂ s₂(t) } ∈ ℝ≥0∞` (`⊤` if unmet).
* `symmMeetingTime`, `symmExpectedTime`, `symmetricRendezvousValue` (`R^s`): the undirected
  symmetric rendezvous value over the four equally likely initial orientations `(δ₁, δ₂) ∈ {±1}²`.
* `dirMeetingTime`, `dirExpectedTime`, `directedRendezvousValue` (`R_U`): the directed-line
  symmetric rendezvous value (common sense of direction, two equally likely left/right placements).
* `directedRendezvousValue_le_symmetricRendezvousValue`: proof that `R_U ≤ R^s`.
* `GridSeq`, `gridIntPos`, `gridToPure`: integer-turn speed-1 grid strategies `𝒮_G ⊆ 𝒮`, with
  continuity/measurability and the exact integer-time meeting characterization.
-/

set_option autoImplicit false

@[expose] public section

open scoped ENNReal NNReal
open MeasureTheory Filter Topology

namespace AlpernRendezvous

namespace PureStrategy

@[ext]
lemma ext {s₁ s₂ : PureStrategy} (h : ∀ t, s₁.pos t = s₂.pos t) : s₁ = s₂ := by
  cases s₁; cases s₂; congr; funext t; exact h t

lemma continuous_pos (s : PureStrategy) : Continuous s.pos :=
  s.lipschitz.continuous

lemma dist_pos_le (s : PureStrategy) (t₁ t₂ : NNReal) :
    |s.pos t₁ - s.pos t₂| ≤ |(t₁ : ℝ) - (t₂ : ℝ)| := by
  have h := s.lipschitz.dist_le_mul t₁ t₂
  simpa [Real.dist_eq, NNReal.dist_eq] using h

lemma abs_pos_le (s : PureStrategy) (t : NNReal) : |s.pos t| ≤ (t : ℝ) := by
  have h := s.dist_pos_le t 0
  rw [s.pos_zero] at h
  simpa [abs_of_nonneg t.coe_nonneg] using h

lemma isInducing_pos : IsInducing PureStrategy.pos := ⟨rfl⟩

lemma continuous_eval (t : NNReal) : Continuous (fun s : PureStrategy => s.pos t) :=
  (continuous_apply t).comp isInducing_pos.continuous

/-- Restriction of a pure strategy to nonnegative rational times. -/
def restrictRat (s : PureStrategy) (q : {q : ℚ // 0 ≤ q}) : ℝ :=
  s.pos ⟨(q.1 : ℝ), by exact_mod_cast q.2⟩

lemma isInducing_restrictRat : IsInducing restrictRat := by
  rw [isInducing_iff_nhds]
  intro s
  refine le_antisymm ?_ ?_
  · rw [← Filter.tendsto_iff_comap]
    exact (continuous_pi fun (q : {q : ℚ // 0 ≤ q}) =>
      continuous_eval ⟨(q.1 : ℝ), by exact_mod_cast q.2⟩).tendsto s
  · rw [isInducing_pos.nhds_eq_comap, ← Filter.tendsto_iff_comap, tendsto_pi_nhds]
    intro t
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε3 : (0 : ℝ) < ε / 3 := by linarith
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ) + ε / 3 by linarith)
    have hq_nn : (0 : ℚ) ≤ q := by
      have : (0 : ℝ) ≤ (q : ℝ) := le_trans t.coe_nonneg (le_of_lt hq_lo)
      exact_mod_cast this
    let q' : {q : ℚ // 0 ≤ q} := ⟨q, hq_nn⟩
    let tq : NNReal := ⟨(q : ℝ), by exact_mod_cast hq_nn⟩
    have htq_dist : |(t : ℝ) - (tq : ℝ)| < ε / 3 := by
      change |(t : ℝ) - (q : ℝ)| < ε / 3
      rw [abs_sub_lt_iff]
      constructor <;> linarith
    have hmem : {f : ({q : ℚ // 0 ≤ q} → ℝ) | dist (f q') (restrictRat s q') < ε / 3} ∈
        nhds (restrictRat s) := by
      have hopen : IsOpen {f : ({q : ℚ // 0 ≤ q} → ℝ) |
          dist (f q') (restrictRat s q') < ε / 3} :=
        isOpen_lt ((continuous_apply q').dist continuous_const) continuous_const
      refine hopen.mem_nhds ?_
      simp [hε3]
    refine Filter.mem_of_superset (Filter.preimage_mem_comap hmem) ?_
    intro x hx
    change dist (x.pos t) (s.pos t) < ε
    rw [Real.dist_eq]
    have hx_q : |x.pos tq - s.pos tq| < ε / 3 := by
      simpa [Set.mem_preimage, restrictRat, q', tq, Real.dist_eq] using hx
    have h1 : |x.pos t - x.pos tq| ≤ |(t : ℝ) - (tq : ℝ)| := x.dist_pos_le t tq
    have h2 : |s.pos tq - s.pos t| ≤ |(tq : ℝ) - (t : ℝ)| := s.dist_pos_le tq t
    have htri : |x.pos t - s.pos t| ≤
        |x.pos t - x.pos tq| + |x.pos tq - s.pos tq| + |s.pos tq - s.pos t| := by
      have ha : x.pos t - s.pos t =
          (x.pos t - x.pos tq) + (x.pos tq - s.pos tq) + (s.pos tq - s.pos t) := by ring
      rw [ha]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have h2' : |s.pos tq - s.pos t| < ε / 3 := by
      rw [abs_sub_comm] at htq_dist
      exact lt_of_le_of_lt h2 htq_dist
    linarith

instance instSecondCountableTopology : SecondCountableTopology PureStrategy :=
  isInducing_restrictRat.secondCountableTopology

instance instBorelSpace : BorelSpace PureStrategy := ⟨rfl⟩

lemma measurable_eval (t : NNReal) : Measurable (fun s : PureStrategy => s.pos t) :=
  (continuous_eval t).measurable

/-- Negation (direction reversal) of a pure strategy: `(-s)(t) = -s(t)`. -/
def neg (s : PureStrategy) : PureStrategy where
  pos t := -s.pos t
  pos_zero := by simp [s.pos_zero]
  lipschitz := by
    intro t₁ t₂
    simpa [edist_neg_neg] using s.lipschitz t₁ t₂

@[simp] lemma neg_pos (s : PureStrategy) (t : NNReal) : s.neg.pos t = -s.pos t := rfl

@[simp] lemma neg_neg (s : PureStrategy) : s.neg.neg = s := by
  ext t; simp

lemma continuous_neg : Continuous PureStrategy.neg := by
  rw [isInducing_pos.continuous_iff]
  exact continuous_pi fun t => (continuous_eval t).neg

lemma measurable_neg : Measurable PureStrategy.neg :=
  continuous_neg.measurable

/-- Joint evaluation `(s, t) ↦ s.pos t` is continuous on `PureStrategy × ℝ≥0`
(confirming that the pointwise topology on `PureStrategy` agrees with uniform convergence on
compact subsets). -/
lemma continuous_eval_prod : Continuous (fun p : PureStrategy × NNReal => p.1.pos p.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨s₀, t₀⟩
  change Tendsto (fun p : PureStrategy × NNReal => p.1.pos p.2) (nhds (s₀, t₀)) (nhds (s₀.pos t₀))
  rw [Metric.tendsto_nhds, nhds_prod_eq]
  intro ε hε
  have hε2 : (0 : ℝ) < ε / 2 := by linarith
  have hs_nhds : {s : PureStrategy | |s.pos t₀ - s₀.pos t₀| < ε / 2} ∈ nhds s₀ := by
    have hopen : IsOpen {s : PureStrategy | dist (s.pos t₀) (s₀.pos t₀) < ε / 2} :=
      isOpen_lt ((continuous_eval t₀).dist continuous_const) continuous_const
    simpa [Real.dist_eq] using hopen.mem_nhds (by simpa using hε2)
  have ht_nhds : {t : NNReal | |(t : ℝ) - (t₀ : ℝ)| < ε / 2} ∈ nhds t₀ := by
    have hopen : IsOpen {t : NNReal | dist t t₀ < ε / 2} :=
      isOpen_lt (continuous_id.dist continuous_const) continuous_const
    simpa [NNReal.dist_eq] using hopen.mem_nhds (by simpa using hε2)
  refine Filter.mem_of_superset (Filter.prod_mem_prod hs_nhds ht_nhds) ?_
  intro ⟨s, t⟩ ⟨hs, ht⟩
  change dist (s.pos t) (s₀.pos t₀) < ε
  rw [Real.dist_eq]
  have hs' : |s.pos t₀ - s₀.pos t₀| < ε / 2 := hs
  have ht' : |(t : ℝ) - (t₀ : ℝ)| < ε / 2 := ht
  have h1 : |s.pos t - s.pos t₀| ≤ |(t : ℝ) - (t₀ : ℝ)| := s.dist_pos_le t t₀
  have htri : |s.pos t - s₀.pos t₀| ≤ |s.pos t - s.pos t₀| + |s.pos t₀ - s₀.pos t₀| := by
    have ha : s.pos t - s₀.pos t₀ = (s.pos t - s.pos t₀) + (s.pos t₀ - s₀.pos t₀) := by ring
    rw [ha]; exact abs_add_le _ _
  linarith

end PureStrategy

lemma orientedMeetingTime_le_of_eq {δ₁ δ₂ : ℝ} {s₁ s₂ : PureStrategy} {r : NNReal}
    (h : δ₁ * s₁.pos r = 2 + δ₂ * s₂.pos r) :
    orientedMeetingTime δ₁ δ₂ s₁ s₂ ≤ (r : ℝ≥0∞) :=
  sInf_le ⟨r, rfl, h⟩

lemma orientedMeetingTime_le_iff_exists (δ₁ δ₂ : ℝ) (s₁ s₂ : PureStrategy) (T : NNReal) :
    orientedMeetingTime δ₁ δ₂ s₁ s₂ ≤ (T : ℝ≥0∞) ↔
      ∃ r : NNReal, r ≤ T ∧ δ₁ * s₁.pos r = 2 + δ₂ * s₂.pos r := by
  constructor
  · intro hle
    by_contra hno
    push Not at hno
    let f : NNReal → ℝ := fun r => δ₁ * s₁.pos r - (2 + δ₂ * s₂.pos r)
    have hf_cont : Continuous f :=
      (continuous_const.mul s₁.continuous_pos).sub
        (continuous_const.add (continuous_const.mul s₂.continuous_pos))
    have hclosed : IsClosed {r : NNReal | f r = 0} :=
      isClosed_eq hf_cont continuous_const
    have hopen : IsOpen ({r : NNReal | f r = 0}ᶜ) := hclosed.isOpen_compl
    have hT_mem : T ∈ {r : NNReal | f r = 0}ᶜ := by
      intro hfr
      exact hno T le_rfl (sub_eq_zero.mp hfr)
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen T hT_mem
    let δ : NNReal := ⟨ε / 2, by linarith⟩
    let T' : NNReal := T + δ
    have hδ_pos : (0 : NNReal) < δ := by
      exact NNReal.coe_pos.mp (show (0 : ℝ) < ε / 2 by linarith)
    have hT_lt : (T : ℝ≥0∞) < (T' : ℝ≥0∞) := by
      rw [ENNReal.coe_lt_coe]
      exact lt_add_of_pos_right T hδ_pos
    have hlb : (T' : ℝ≥0∞) ≤ orientedMeetingTime δ₁ δ₂ s₁ s₂ := by
      refine le_sInf ?_
      rintro t ⟨r, rfl, hr⟩
      rw [ENNReal.coe_le_coe]
      by_contra hlt
      push Not at hlt
      by_cases hrT : r ≤ T
      · exact hno r hrT hr
      · push Not at hrT
        have hdist : dist r T < ε := by
          rw [NNReal.dist_eq]
          have hrT_real : (T : ℝ) < (r : ℝ) := NNReal.coe_lt_coe.mpr hrT
          rw [abs_of_pos (sub_pos.mpr hrT_real)]
          have hlt' : (r : ℝ) < (T : ℝ) + ε / 2 := by
            have h1 : (r : ℝ) < ((T + δ : NNReal) : ℝ) := NNReal.coe_lt_coe.mpr hlt
            rw [NNReal.coe_add] at h1
            exact h1
          linarith
        have hmem : r ∈ {r : NNReal | f r = 0}ᶜ := hball hdist
        exact hmem (sub_eq_zero.mpr hr)
    exact not_lt_of_ge (le_trans hlb hle) hT_lt
  · rintro ⟨r, hrT, hr⟩
    exact le_trans (orientedMeetingTime_le_of_eq hr) (ENNReal.coe_le_coe.mpr hrT)

lemma orientedMeetingTime_attained {δ₁ δ₂ : ℝ} {s₁ s₂ : PureStrategy}
    (hfin : orientedMeetingTime δ₁ δ₂ s₁ s₂ < ⊤) :
    ∃ r : NNReal, orientedMeetingTime δ₁ δ₂ s₁ s₂ = (r : ℝ≥0∞) ∧
      δ₁ * s₁.pos r = 2 + δ₂ * s₂.pos r := by
  let r₀ : NNReal := (orientedMeetingTime δ₁ δ₂ s₁ s₂).toNNReal
  have hr₀ : orientedMeetingTime δ₁ δ₂ s₁ s₂ = (r₀ : ℝ≥0∞) :=
    (ENNReal.coe_toNNReal hfin.ne).symm
  have hle : orientedMeetingTime δ₁ δ₂ s₁ s₂ ≤ (r₀ : ℝ≥0∞) := le_of_eq hr₀
  obtain ⟨r, hr_le, hreq⟩ := (orientedMeetingTime_le_iff_exists δ₁ δ₂ s₁ s₂ r₀).mp hle
  have hr_ge : r₀ ≤ r := by
    rw [← ENNReal.coe_le_coe, ← hr₀]
    exact orientedMeetingTime_le_of_eq hreq
  have heq : r = r₀ := le_antisymm hr_le hr_ge
  subst heq
  exact ⟨r₀, hr₀, hreq⟩

lemma orientedMeetingTime_neg_neg (s₁ s₂ : PureStrategy) :
    orientedMeetingTime (-1) (-1) s₁ s₂ = orientedMeetingTime 1 1 s₂ s₁ := by
  unfold orientedMeetingTime
  congr 1; ext t; constructor <;> (rintro ⟨r, rfl, h⟩; exact ⟨r, rfl, by linarith⟩)

lemma orientedMeetingTime_neg_left (δ₁ δ₂ : ℝ) (s₁ s₂ : PureStrategy) :
    orientedMeetingTime δ₁ δ₂ s₁.neg s₂ = orientedMeetingTime (-δ₁) δ₂ s₁ s₂ := by
  unfold orientedMeetingTime
  congr 1; ext t; constructor <;>
    (rintro ⟨r, rfl, h⟩; refine ⟨r, rfl, ?_⟩; simp only [PureStrategy.neg_pos] at h ⊢; linarith)

lemma orientedMeetingTime_neg_right (δ₁ δ₂ : ℝ) (s₁ s₂ : PureStrategy) :
    orientedMeetingTime δ₁ δ₂ s₁ s₂.neg = orientedMeetingTime δ₁ (-δ₂) s₁ s₂ := by
  unfold orientedMeetingTime
  congr 1; ext t; constructor <;>
    (rintro ⟨r, rfl, h⟩; refine ⟨r, rfl, ?_⟩; simp only [PureStrategy.neg_pos] at h ⊢; linarith)

lemma orientedMeetingTime_swap (δ₁ δ₂ : ℝ) (s₁ s₂ : PureStrategy) :
    orientedMeetingTime δ₁ δ₂ s₂ s₁ = orientedMeetingTime (-δ₂) (-δ₁) s₁ s₂ := by
  unfold orientedMeetingTime
  congr 1; ext t; constructor <;> (rintro ⟨r, rfl, h⟩; exact ⟨r, rfl, by linarith⟩)

lemma isClosed_orientedMeetingTime_le (δ₁ δ₂ : ℝ) (T : NNReal) :
    IsClosed {p : PureStrategy × PureStrategy |
      orientedMeetingTime δ₁ δ₂ p.1 p.2 ≤ (T : ℝ≥0∞)} := by
  let S : Set ((PureStrategy × PureStrategy) × Set.Icc (0 : NNReal) T) :=
    {q | δ₁ * q.1.1.pos q.2.1 = 2 + δ₂ * q.1.2.pos q.2.1}
  have hS_closed : IsClosed S := by
    refine isClosed_eq ?_ ?_
    · exact continuous_const.mul
        (PureStrategy.continuous_eval_prod.comp
          ((continuous_fst.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
    · exact continuous_const.add (continuous_const.mul
        (PureStrategy.continuous_eval_prod.comp
          ((continuous_snd.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))))
  have heq : {p : PureStrategy × PureStrategy |
      orientedMeetingTime δ₁ δ₂ p.1 p.2 ≤ (T : ℝ≥0∞)} = Prod.fst '' S := by
    ext p
    constructor
    · intro hp
      obtain ⟨r, hrT, hr⟩ := (orientedMeetingTime_le_iff_exists δ₁ δ₂ p.1 p.2 T).mp hp
      exact ⟨(p, ⟨r, zero_le, hrT⟩), hr, rfl⟩
    · rintro ⟨⟨p', ⟨r, _, hrT⟩⟩, hr, rfl⟩
      exact (orientedMeetingTime_le_iff_exists δ₁ δ₂ p'.1 p'.2 T).mpr ⟨r, hrT, hr⟩
  rw [heq]
  have : CompactSpace (Set.Icc (0 : NNReal) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact isClosedMap_fst_of_compactSpace S hS_closed

lemma measurable_orientedMeetingTime (δ₁ δ₂ : ℝ) :
    Measurable (fun p : PureStrategy × PureStrategy => orientedMeetingTime δ₁ δ₂ p.1 p.2) := by
  refine measurable_of_Iic fun a => ?_
  by_cases ha : a = ⊤
  · subst ha; simp
  · have hclosed := isClosed_orientedMeetingTime_le δ₁ δ₂ a.toNNReal
    have heq : (fun p : PureStrategy × PureStrategy => orientedMeetingTime δ₁ δ₂ p.1 p.2) ⁻¹'
        Set.Iic a =
        {p : PureStrategy × PureStrategy |
          orientedMeetingTime δ₁ δ₂ p.1 p.2 ≤ (a.toNNReal : ℝ≥0∞)} := by
      ext p; simp [ENNReal.coe_toNNReal ha]
    rw [heq]
    exact hclosed.measurableSet

lemma measurable_symmMeetingTime :
    Measurable (fun p : PureStrategy × PureStrategy => symmMeetingTime p.1 p.2) := by
  unfold symmMeetingTime
  exact (((((measurable_orientedMeetingTime 1 1).add (measurable_orientedMeetingTime (-1) (-1))).add
    (measurable_orientedMeetingTime 1 (-1))).add
    (measurable_orientedMeetingTime (-1) 1)).div_const 4)

lemma measurable_dirMeetingTime :
    Measurable (fun p : PureStrategy × PureStrategy => dirMeetingTime p.1 p.2) := by
  unfold dirMeetingTime
  exact (((measurable_orientedMeetingTime 1 1).add
    ((measurable_orientedMeetingTime 1 1).comp measurable_swap)).div_const 2)

/-- Randomly flipping a mixed strategy's orientation yields a directed-line mixed strategy
whose expected meeting time equals the undirected expected meeting time of `x`. -/
noncomputable def symmetrizeMixed (x : MixedStrategy) : MixedStrategy where
  measure := (1 / 2 : ℝ≥0∞) • x.measure + (1 / 2 : ℝ≥0∞) • x.measure.map PureStrategy.neg
  isProb := by
    refine ⟨?_⟩
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.map_apply PureStrategy.measurable_neg MeasurableSet.univ, Set.preimage_univ,
      measure_univ, mul_one]
    exact ENNReal.add_halves 1

private lemma dirMeetingTime_symm_avg (s₁ s₂ : PureStrategy) :
    (1 / 4 : ℝ≥0∞) * dirMeetingTime s₁ s₂ + (1 / 4 : ℝ≥0∞) * dirMeetingTime s₁ s₂.neg +
    (1 / 4 : ℝ≥0∞) * dirMeetingTime s₁.neg s₂ + (1 / 4 : ℝ≥0∞) * dirMeetingTime s₁.neg s₂.neg =
    symmMeetingTime s₁ s₂ := by
  unfold dirMeetingTime symmMeetingTime
  rw [orientedMeetingTime_neg_right, orientedMeetingTime_neg_left,
    orientedMeetingTime_neg_left, orientedMeetingTime_neg_right,
    orientedMeetingTime_neg_left, orientedMeetingTime_neg_right,
    orientedMeetingTime_neg_left, orientedMeetingTime_neg_right]
  have hs1 : orientedMeetingTime 1 1 s₂ s₁ = orientedMeetingTime (-1) (-1) s₁ s₂ :=
    (orientedMeetingTime_neg_neg s₁ s₂).symm
  have hs2 : orientedMeetingTime (-1) 1 s₂ s₁ = orientedMeetingTime (-1) 1 s₁ s₂ := by
    simpa using orientedMeetingTime_swap (-1) 1 s₁ s₂
  have hs3 : orientedMeetingTime 1 (-1) s₂ s₁ = orientedMeetingTime 1 (-1) s₁ s₂ := by
    simpa using orientedMeetingTime_swap 1 (-1) s₁ s₂
  have hs4 : orientedMeetingTime (-1) (-1) s₂ s₁ = orientedMeetingTime 1 1 s₁ s₂ := by
    simpa using orientedMeetingTime_swap (-1) (-1) s₁ s₂
  rw [hs1, hs2, hs3, hs4]
  set a := orientedMeetingTime 1 1 s₁ s₂
  set b := orientedMeetingTime (-1) (-1) s₁ s₂
  set c := orientedMeetingTime 1 (-1) s₁ s₂
  set d := orientedMeetingTime (-1) 1 s₁ s₂
  simp only [div_eq_mul_inv]
  have h42 : (1 / 4 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = (8 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have h28 : (2 : ℝ≥0∞) * (8 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
    rw [show (8 : ℝ≥0∞) = 2 * 4 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  calc (1 / 4 : ℝ≥0∞) * ((a + b) * 2⁻¹) + (1 / 4 : ℝ≥0∞) * ((c + d) * 2⁻¹) +
        (1 / 4 : ℝ≥0∞) * ((d + c) * 2⁻¹) + (1 / 4 : ℝ≥0∞) * ((b + a) * 2⁻¹)
      = (8 : ℝ≥0∞)⁻¹ * (a + b) + (8 : ℝ≥0∞)⁻¹ * (c + d) +
        (8 : ℝ≥0∞)⁻¹ * (d + c) + (8 : ℝ≥0∞)⁻¹ * (b + a) := by
        have hstep : ∀ u : ℝ≥0∞, (1 / 4 : ℝ≥0∞) * (u * 2⁻¹) = (8 : ℝ≥0∞)⁻¹ * u := by
          intro u; rw [mul_comm u 2⁻¹, ← mul_assoc, h42]
        rw [hstep, hstep, hstep, hstep]
    _ = (8 : ℝ≥0∞)⁻¹ * ((a + b) + (c + d) + (d + c) + (b + a)) := by
        simp only [mul_add]
    _ = (8 : ℝ≥0∞)⁻¹ * (2 * (a + b + c + d)) := by
        congr 1; rw [two_mul]; ring
    _ = (a + b + c + d) * 4⁻¹ := by
        rw [← mul_assoc, mul_comm (8 : ℝ≥0∞)⁻¹ 2, h28, mul_comm]

private lemma lintegral_quarter_sum {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f₁ f₂ f₃ f₄ g : α → ℝ≥0∞}
    (h₁ : Measurable f₁) (h₂ : Measurable f₂) (h₃ : Measurable f₃) (h₄ : Measurable f₄)
    (heq : ∀ a, (1 / 4 : ℝ≥0∞) * f₁ a + (1 / 4 : ℝ≥0∞) * f₂ a +
                (1 / 4 : ℝ≥0∞) * f₃ a + (1 / 4 : ℝ≥0∞) * f₄ a = g a) :
    (1 / 4 : ℝ≥0∞) * ∫⁻ a, f₁ a ∂μ + (1 / 4 : ℝ≥0∞) * ∫⁻ a, f₂ a ∂μ +
    (1 / 4 : ℝ≥0∞) * ∫⁻ a, f₃ a ∂μ + (1 / 4 : ℝ≥0∞) * ∫⁻ a, f₄ a ∂μ =
      ∫⁻ a, g a ∂μ := by
  have hm1 : Measurable (fun a => (1 / 4 : ℝ≥0∞) * f₁ a) := h₁.const_mul _
  have hm2 : Measurable (fun a => (1 / 4 : ℝ≥0∞) * f₂ a) := h₂.const_mul _
  have hm3 : Measurable (fun a => (1 / 4 : ℝ≥0∞) * f₃ a) := h₃.const_mul _
  have hm12 : Measurable (fun a => (1 / 4 : ℝ≥0∞) * f₁ a + (1 / 4 : ℝ≥0∞) * f₂ a) := hm1.add hm2
  have hm123 : Measurable (fun a => (1 / 4 : ℝ≥0∞) * f₁ a + (1 / 4 : ℝ≥0∞) * f₂ a +
      (1 / 4 : ℝ≥0∞) * f₃ a) := hm12.add hm3
  calc (1 / 4 : ℝ≥0∞) * ∫⁻ a, f₁ a ∂μ + (1 / 4 : ℝ≥0∞) * ∫⁻ a, f₂ a ∂μ +
        (1 / 4 : ℝ≥0∞) * ∫⁻ a, f₃ a ∂μ + (1 / 4 : ℝ≥0∞) * ∫⁻ a, f₄ a ∂μ
      = ∫⁻ a, (1 / 4 : ℝ≥0∞) * f₁ a ∂μ + ∫⁻ a, (1 / 4 : ℝ≥0∞) * f₂ a ∂μ +
        ∫⁻ a, (1 / 4 : ℝ≥0∞) * f₃ a ∂μ + ∫⁻ a, (1 / 4 : ℝ≥0∞) * f₄ a ∂μ := by
        rw [lintegral_const_mul _ h₁, lintegral_const_mul _ h₂,
          lintegral_const_mul _ h₃, lintegral_const_mul _ h₄]
    _ = ∫⁻ a, ((1 / 4 : ℝ≥0∞) * f₁ a + (1 / 4 : ℝ≥0∞) * f₂ a) ∂μ +
        ∫⁻ a, (1 / 4 : ℝ≥0∞) * f₃ a ∂μ + ∫⁻ a, (1 / 4 : ℝ≥0∞) * f₄ a ∂μ := by
        rw [← lintegral_add_left hm1]
    _ = ∫⁻ a, ((1 / 4 : ℝ≥0∞) * f₁ a + (1 / 4 : ℝ≥0∞) * f₂ a + (1 / 4 : ℝ≥0∞) * f₃ a) ∂μ +
        ∫⁻ a, (1 / 4 : ℝ≥0∞) * f₄ a ∂μ := by
        rw [← lintegral_add_left hm12]
    _ = ∫⁻ a, ((1 / 4 : ℝ≥0∞) * f₁ a + (1 / 4 : ℝ≥0∞) * f₂ a +
        (1 / 4 : ℝ≥0∞) * f₃ a + (1 / 4 : ℝ≥0∞) * f₄ a) ∂μ := by
        rw [← lintegral_add_left hm123]
    _ = ∫⁻ a, g a ∂μ := lintegral_congr heq

private lemma measurable_dirMeetingTime_right (s₁ : PureStrategy) :
    Measurable (fun s₂ : PureStrategy => dirMeetingTime s₁ s₂) :=
  measurable_dirMeetingTime.comp (Measurable.prodMk (measurable_const (a := s₁)) measurable_id)

private lemma lintegral_dirMeetingTime_symm_avg (μ : Measure PureStrategy) (s₁ : PureStrategy) :
    (1 / 4 : ℝ≥0∞) * ∫⁻ s₂, dirMeetingTime s₁ s₂ ∂μ +
    (1 / 4 : ℝ≥0∞) * ∫⁻ s₂, dirMeetingTime s₁ s₂.neg ∂μ +
    (1 / 4 : ℝ≥0∞) * ∫⁻ s₂, dirMeetingTime s₁.neg s₂ ∂μ +
    (1 / 4 : ℝ≥0∞) * ∫⁻ s₂, dirMeetingTime s₁.neg s₂.neg ∂μ =
    ∫⁻ s₂, symmMeetingTime s₁ s₂ ∂μ :=
  lintegral_quarter_sum μ
    (measurable_dirMeetingTime_right s₁)
    ((measurable_dirMeetingTime_right s₁).comp PureStrategy.measurable_neg)
    (measurable_dirMeetingTime_right s₁.neg)
    ((measurable_dirMeetingTime_right s₁.neg).comp PureStrategy.measurable_neg)
    (fun s₂ => dirMeetingTime_symm_avg s₁ s₂)

lemma dirExpectedTime_symmetrizeMixed (x : MixedStrategy) :
    dirExpectedTime (symmetrizeMixed x) = symmExpectedTime x := by
  unfold dirExpectedTime symmExpectedTime
  set μ : Measure PureStrategy := x.measure
  have hμ : IsProbabilityMeasure μ := x.isProb
  set ν : Measure PureStrategy := μ.map PureStrategy.neg
  have hν : IsProbabilityMeasure ν := inferInstance
  set ρ : Measure PureStrategy := (1 / 2 : ℝ≥0∞) • μ + (1 / 2 : ℝ≥0∞) • ν
  have hρ : IsProbabilityMeasure ρ := (symmetrizeMixed x).isProb
  change ∫⁻ p, dirMeetingTime p.1 p.2 ∂(ρ.prod ρ) = ∫⁻ p, symmMeetingTime p.1 p.2 ∂(μ.prod μ)
  rw [lintegral_prod _ measurable_dirMeetingTime.aemeasurable]
  rw [lintegral_prod _ measurable_symmMeetingTime.aemeasurable]
  have hinner : ∀ s₁ : PureStrategy,
      ∫⁻ s₂, dirMeetingTime s₁ s₂ ∂ρ =
      (1 / 2 : ℝ≥0∞) * ∫⁻ s₂, dirMeetingTime s₁ s₂ ∂μ +
      (1 / 2 : ℝ≥0∞) * ∫⁻ s₂, dirMeetingTime s₁ s₂.neg ∂μ := by
    intro s₁
    have hm_s1 : Measurable (fun s₂ : PureStrategy => dirMeetingTime s₁ s₂) :=
      measurable_dirMeetingTime_right s₁
    simp only [ρ, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul, ν,
      lintegral_map hm_s1 PureStrategy.measurable_neg]
  simp_rw [hinner]
  have houter_f1 : Measurable (fun s₁ : PureStrategy => ∫⁻ s₂, dirMeetingTime s₁ s₂ ∂μ) :=
    measurable_dirMeetingTime.lintegral_prod_right'
  have houter_f2 : Measurable (fun s₁ : PureStrategy => ∫⁻ s₂, dirMeetingTime s₁ s₂.neg ∂μ) :=
    (measurable_dirMeetingTime.comp
      (measurable_fst.prodMk (PureStrategy.measurable_neg.comp measurable_snd))).lintegral_prod_right'
  have houter_m : Measurable (fun s₁ : PureStrategy =>
      (1 / 2 : ℝ≥0∞) * ∫⁻ s₂, dirMeetingTime s₁ s₂ ∂μ +
      (1 / 2 : ℝ≥0∞) * ∫⁻ s₂, dirMeetingTime s₁ s₂.neg ∂μ) :=
    (houter_f1.const_mul _).add (houter_f2.const_mul _)
  have houter_f3 : Measurable (fun s₁ : PureStrategy => ∫⁻ s₂, dirMeetingTime s₁.neg s₂ ∂μ) :=
    houter_f1.comp PureStrategy.measurable_neg
  have houter_f4 : Measurable (fun s₁ : PureStrategy => ∫⁻ s₂, dirMeetingTime s₁.neg s₂.neg ∂μ) :=
    houter_f2.comp PureStrategy.measurable_neg
  simp only [ρ, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul, ν]
  rw [lintegral_map houter_m PureStrategy.measurable_neg]
  rw [lintegral_add_left (houter_f1.const_mul _),
    lintegral_add_left (houter_f3.const_mul _),
    lintegral_const_mul _ houter_f1, lintegral_const_mul _ houter_f2,
    lintegral_const_mul _ houter_f3, lintegral_const_mul _ houter_f4]
  have hq : (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = (1 / 4 : ℝ≥0∞) := by
    rw [one_div, one_div, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  calc (1 / 2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * ∫⁻ s₁, (∫⁻ s₂, dirMeetingTime s₁ s₂ ∂μ) ∂μ +
          (1 / 2 : ℝ≥0∞) * ∫⁻ s₁, (∫⁻ s₂, dirMeetingTime s₁ s₂.neg ∂μ) ∂μ) +
        (1 / 2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * ∫⁻ s₁, (∫⁻ s₂, dirMeetingTime s₁.neg s₂ ∂μ) ∂μ +
          (1 / 2 : ℝ≥0∞) * ∫⁻ s₁, (∫⁻ s₂, dirMeetingTime s₁.neg s₂.neg ∂μ) ∂μ)
      = (1 / 4 : ℝ≥0∞) * ∫⁻ s₁, (∫⁻ s₂, dirMeetingTime s₁ s₂ ∂μ) ∂μ +
        (1 / 4 : ℝ≥0∞) * ∫⁻ s₁, (∫⁻ s₂, dirMeetingTime s₁ s₂.neg ∂μ) ∂μ +
        (1 / 4 : ℝ≥0∞) * ∫⁻ s₁, (∫⁻ s₂, dirMeetingTime s₁.neg s₂ ∂μ) ∂μ +
        (1 / 4 : ℝ≥0∞) * ∫⁻ s₁, (∫⁻ s₂, dirMeetingTime s₁.neg s₂.neg ∂μ) ∂μ := by
        simp only [mul_add, ← mul_assoc, hq, add_assoc]
    _ = ∫⁻ s₁, (∫⁻ s₂, symmMeetingTime s₁ s₂ ∂μ) ∂μ :=
        lintegral_quarter_sum μ houter_f1 houter_f2 houter_f3 houter_f4
          (lintegral_dirMeetingTime_symm_avg μ)

/-- Directed-line lower bound: `R_U ≤ R^s` (Han et al. 2008, §3.2). -/
theorem directedRendezvousValue_le_symmetricRendezvousValue :
    directedRendezvousValue ≤ symmetricRendezvousValue := by
  refine le_iInf fun x => ?_
  calc directedRendezvousValue
      ≤ dirExpectedTime (symmetrizeMixed x) := iInf_le _ _
    _ = symmExpectedTime x := dirExpectedTime_symmetrizeMixed x

/-! ## Grid Strategies (`𝒮_G`) -/

/-- An infinite sequence of unit-speed integer-time steps (`true ↦ +1`, `false ↦ -1`). -/
abbrev GridSeq : Type := ℕ → Bool

/-- Step direction as an integer (`+1` or `-1`). -/
def stepInt (b : Bool) : ℤ := if b then 1 else -1

/-- Step direction as a real (`+1` or `-1`). -/
def stepReal (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma stepInt_cast (b : Bool) : (stepInt b : ℝ) = stepReal b := by
  cases b <;> simp [stepInt, stepReal]

/-- Integer position of a grid strategy at integer time `k : ℕ`. -/
def gridIntPos (g : GridSeq) : ℕ → ℤ
  | 0 => 0
  | k + 1 => gridIntPos g k + stepInt (g k)

@[simp] lemma gridIntPos_zero (g : GridSeq) : gridIntPos g 0 = 0 := rfl

@[simp] lemma gridIntPos_succ (g : GridSeq) (k : ℕ) :
    gridIntPos g (k + 1) = gridIntPos g k + stepInt (g k) := rfl

lemma gridIntPos_parity (g : GridSeq) (k : ℕ) : (gridIntPos g k + k) % 2 = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [gridIntPos_succ, Nat.cast_add, Nat.cast_one]
    cases g k <;> simp [stepInt] <;> omega

lemma gridIntPos_neg (g : GridSeq) (k : ℕ) :
    gridIntPos (fun n => !(g n)) k = -gridIntPos g k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [gridIntPos_succ, gridIntPos_succ, ih]
    cases g k <;> simp [stepInt] <;> omega

/-- Piecewise-linear position of a grid strategy at continuous time `t : ℝ≥0`. -/
noncomputable def gridPosReal (g : GridSeq) (t : NNReal) : ℝ :=
  (gridIntPos g ⌊(t : ℝ)⌋₊ : ℝ) + ((t : ℝ) - (⌊(t : ℝ)⌋₊ : ℝ)) * stepReal (g ⌊(t : ℝ)⌋₊)

lemma gridPosReal_nat (g : GridSeq) (k : ℕ) : gridPosReal g (k : NNReal) = (gridIntPos g k : ℝ) := by
  unfold gridPosReal
  simp [Nat.floor_natCast]

lemma gridPosReal_zero (g : GridSeq) : gridPosReal g 0 = 0 := by
  simpa using gridPosReal_nat g 0

lemma gridPosReal_Icc (g : GridSeq) (k : ℕ) {t : NNReal}
    (hk1 : (k : ℝ) ≤ (t : ℝ)) (hk2 : (t : ℝ) ≤ (k : ℝ) + 1) :
    gridPosReal g t = (gridIntPos g k : ℝ) + ((t : ℝ) - (k : ℝ)) * stepReal (g k) := by
  by_cases hlt : (t : ℝ) < (k : ℝ) + 1
  · have hfl : ⌊(t : ℝ)⌋₊ = k := (Nat.floor_eq_iff t.coe_nonneg).mpr ⟨hk1, hlt⟩
    simp [gridPosReal, hfl]
  · have heq : (t : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have ht : t = ((k + 1 : ℕ) : NNReal) := NNReal.coe_injective heq
    rw [ht, gridPosReal_nat, gridIntPos_succ, Int.cast_add, stepInt_cast]
    push_cast; ring

lemma gridPosReal_abs_sub_le_of_le (g : GridSeq) {t₁ t₂ : NNReal} (h : t₁ ≤ t₂) :
    |gridPosReal g t₂ - gridPosReal g t₁| ≤ (t₂ : ℝ) - (t₁ : ℝ) := by
  set k₁ := ⌊(t₁ : ℝ)⌋₊
  set k₂ := ⌊(t₂ : ℝ)⌋₊
  have hk_le : k₁ ≤ k₂ := Nat.floor_mono (show (t₁ : ℝ) ≤ (t₂ : ℝ) from h)
  suffices ∀ d : ℕ, ∀ a b : NNReal, a ≤ b → ⌊(b : ℝ)⌋₊ = ⌊(a : ℝ)⌋₊ + d →
      |gridPosReal g b - gridPosReal g a| ≤ (b : ℝ) - (a : ℝ) by
    exact this (k₂ - k₁) t₁ t₂ h (Nat.add_sub_of_le hk_le).symm
  intro d
  induction d with
  | zero =>
    intro a b hab hfl
    have heq : ⌊(b : ℝ)⌋₊ = ⌊(a : ℝ)⌋₊ := by omega
    unfold gridPosReal
    rw [heq]
    have hdiff : ((gridIntPos g ⌊(a : ℝ)⌋₊ : ℝ) + ((b : ℝ) - (⌊(a : ℝ)⌋₊ : ℝ)) * stepReal (g ⌊(a : ℝ)⌋₊)) -
        ((gridIntPos g ⌊(a : ℝ)⌋₊ : ℝ) + ((a : ℝ) - (⌊(a : ℝ)⌋₊ : ℝ)) * stepReal (g ⌊(a : ℝ)⌋₊)) =
        ((b : ℝ) - (a : ℝ)) * stepReal (g ⌊(a : ℝ)⌋₊) := by ring
    rw [hdiff, abs_mul]
    have hs : |stepReal (g ⌊(a : ℝ)⌋₊)| = 1 := by cases g ⌊(a : ℝ)⌋₊ <;> simp [stepReal]
    rw [hs, mul_one, abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ (b : ℝ) from hab))]
  | succ d ih =>
    intro a b hab hfl
    let m : NNReal := ((⌊(a : ℝ)⌋₊ + 1 : ℕ) : NNReal)
    have ham : a ≤ m := by
      change (a : ℝ) ≤ ((⌊(a : ℝ)⌋₊ + 1 : ℕ) : ℝ)
      push_cast; exact le_of_lt (Nat.lt_floor_add_one (a : ℝ))
    have hmb : m ≤ b := by
      change ((⌊(a : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ (b : ℝ)
      have h1 : (⌊(a : ℝ)⌋₊ + 1 : ℕ) ≤ ⌊(b : ℝ)⌋₊ := by omega
      exact le_trans (Nat.cast_le.mpr h1) (Nat.floor_le b.coe_nonneg)
    have h1 : |gridPosReal g m - gridPosReal g a| ≤ (m : ℝ) - (a : ℝ) := by
      have ha1 : (⌊(a : ℝ)⌋₊ : ℝ) ≤ (a : ℝ) := Nat.floor_le a.coe_nonneg
      have ha2 : (a : ℝ) ≤ (⌊(a : ℝ)⌋₊ : ℝ) + 1 := le_of_lt (Nat.lt_floor_add_one (a : ℝ))
      have hm1 : (⌊(a : ℝ)⌋₊ : ℝ) ≤ (m : ℝ) := by dsimp [m]; push_cast; linarith
      have hm2 : (m : ℝ) ≤ (⌊(a : ℝ)⌋₊ : ℝ) + 1 := by dsimp [m]; push_cast; linarith
      rw [gridPosReal_Icc g ⌊(a : ℝ)⌋₊ hm1 hm2, gridPosReal_Icc g ⌊(a : ℝ)⌋₊ ha1 ha2]
      have hdiff : ((gridIntPos g ⌊(a : ℝ)⌋₊ : ℝ) + ((m : ℝ) - (⌊(a : ℝ)⌋₊ : ℝ)) * stepReal (g ⌊(a : ℝ)⌋₊)) -
          ((gridIntPos g ⌊(a : ℝ)⌋₊ : ℝ) + ((a : ℝ) - (⌊(a : ℝ)⌋₊ : ℝ)) * stepReal (g ⌊(a : ℝ)⌋₊)) =
          ((m : ℝ) - (a : ℝ)) * stepReal (g ⌊(a : ℝ)⌋₊) := by ring
      rw [hdiff, abs_mul]
      have hs : |stepReal (g ⌊(a : ℝ)⌋₊)| = 1 := by cases g ⌊(a : ℝ)⌋₊ <;> simp [stepReal]
      rw [hs, mul_one, abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ (m : ℝ) from ham))]
    have hflm : ⌊(b : ℝ)⌋₊ = ⌊(m : ℝ)⌋₊ + d := by
      have hm_coe : (m : ℝ) = ((⌊(a : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by dsimp [m]; norm_cast
      have hfm : ⌊(m : ℝ)⌋₊ = ⌊(a : ℝ)⌋₊ + 1 := by rw [hm_coe, Nat.floor_natCast]
      omega
    have h2 : |gridPosReal g b - gridPosReal g m| ≤ (b : ℝ) - (m : ℝ) := ih m b hmb hflm
    have htri : |gridPosReal g b - gridPosReal g a| ≤
        |gridPosReal g b - gridPosReal g m| + |gridPosReal g m - gridPosReal g a| := by
      have ha : gridPosReal g b - gridPosReal g a =
          (gridPosReal g b - gridPosReal g m) + (gridPosReal g m - gridPosReal g a) := by ring
      rw [ha]; exact abs_add_le _ _
    linarith

/-- Embed an integer-turn grid sequence `g : ℕ → Bool` as a `PureStrategy`. -/
noncomputable def gridToPure (g : GridSeq) : PureStrategy where
  pos := gridPosReal g
  pos_zero := gridPosReal_zero g
  lipschitz := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro t₁ t₂
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, NNReal.dist_eq]
    rcases le_total t₁ t₂ with h | h
    · rw [abs_sub_comm (gridPosReal g t₁), abs_sub_comm (t₁ : ℝ),
        abs_of_nonneg (sub_nonneg.mpr (show (t₁ : ℝ) ≤ (t₂ : ℝ) from h))]
      exact gridPosReal_abs_sub_le_of_le g h
    · rw [abs_of_nonneg (sub_nonneg.mpr (show (t₂ : ℝ) ≤ (t₁ : ℝ) from h))]
      exact gridPosReal_abs_sub_le_of_le g h

@[simp] lemma gridToPure_nat (g : GridSeq) (k : ℕ) :
    (gridToPure g).pos (k : NNReal) = (gridIntPos g k : ℝ) :=
  gridPosReal_nat g k

lemma gridToPure_neg (g : GridSeq) :
    gridToPure (fun n => !(g n)) = (gridToPure g).neg := by
  ext t
  change gridPosReal (fun n => !(g n)) t = -gridPosReal g t
  unfold gridPosReal
  rw [gridIntPos_neg, Int.cast_neg]
  cases h : g ⌊(t : ℝ)⌋₊ <;> simp [stepReal, h] <;> ring

lemma gridIntPos_congr {g₁ g₂ : GridSeq} {k : ℕ} (h : ∀ j < k, g₁ j = g₂ j) :
    gridIntPos g₁ k = gridIntPos g₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [gridIntPos_succ, gridIntPos_succ, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)),
      h k (Nat.lt_succ_self k)]

lemma continuous_gridToPure : Continuous gridToPure := by
  rw [PureStrategy.isInducing_pos.continuous_iff]
  refine continuous_pi fun t => ?_
  set k := ⌊(t : ℝ)⌋₊
  rw [continuous_iff_continuousAt]
  intro g₀
  have hmem : {g : GridSeq | ∀ j < k + 1, g j = g₀ j} ∈ nhds g₀ := by
    have hopen : IsOpen (⋂ j : Fin (k + 1), {g : GridSeq | g j.1 = g₀ j.1}) := by
      refine isOpen_iInter_of_finite fun j => ?_
      have h1 : IsOpen ((fun g : GridSeq => g j.1) ⁻¹' ({g₀ j.1} : Set Bool)) :=
        (isOpen_discrete ({g₀ j.1} : Set Bool)).preimage (continuous_apply j.1)
      simpa [Set.preimage, Set.mem_singleton_iff] using h1
    refine Filter.mem_of_superset (hopen.mem_nhds ?_) ?_
    · simp
    · intro g hg j hj
      exact Set.mem_iInter.mp hg ⟨j, hj⟩
  refine (continuousAt_const (y := gridPosReal g₀ t)).congr ?_
  filter_upwards [hmem] with g hg
  change gridPosReal g₀ t = gridPosReal g t
  unfold gridPosReal
  rw [gridIntPos_congr (fun j hj => (hg j (Nat.lt_succ_of_lt hj)).symm),
    (hg k (Nat.lt_succ_self k)).symm]

lemma measurable_gridToPure : Measurable gridToPure :=
  continuous_gridToPure.measurable

/-- Exact integer-time meeting characterization for grid strategies:
for any two grid sequences `g₁, g₂` and signs `s₁, s₂ ∈ {+1, -1}`, the first continuous
meeting time is always attained at an integer `k : ℕ` (or is `⊤` if never attained). -/
lemma orientedMeetingTime_gridToPure_le_nat {s₁ s₂ : ℤ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (g₁ g₂ : GridSeq) (N : ℕ) :
    orientedMeetingTime (s₁ : ℝ) (s₂ : ℝ) (gridToPure g₁) (gridToPure g₂) ≤ (N : ℝ≥0∞) ↔
      ∃ k : ℕ, k ≤ N ∧ s₁ * gridIntPos g₁ k = 2 + s₂ * gridIntPos g₂ k := by
  have heq_cast : ∀ k : ℕ,
      ((s₁ : ℝ) * (gridToPure g₁).pos (k : NNReal) = 2 + (s₂ : ℝ) * (gridToPure g₂).pos (k : NNReal)) ↔
        s₁ * gridIntPos g₁ k = 2 + s₂ * gridIntPos g₂ k := by
    intro k
    rw [gridToPure_nat, gridToPure_nat]
    exact_mod_cast Iff.rfl
  constructor
  · intro hle
    have hle' : orientedMeetingTime (s₁ : ℝ) (s₂ : ℝ) (gridToPure g₁) (gridToPure g₂) ≤
        ((N : NNReal) : ℝ≥0∞) := by simpa using hle
    obtain ⟨r, hrN, hreq⟩ := (orientedMeetingTime_le_iff_exists _ _ _ _ (N : NNReal)).mp hle'
    let Δ : ℕ → ℤ := fun j => 2 + s₂ * gridIntPos g₂ j - s₁ * gridIntPos g₁ j
    have hΔ0 : Δ 0 = 2 := by simp [Δ]
    have hΔ_even : ∀ j, Δ j % 2 = 0 := by
      intro j
      have hp1 := gridIntPos_parity g₁ j
      have hp2 := gridIntPos_parity g₂ j
      dsimp [Δ]
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> omega
    have hΔ_step : ∀ j, Δ (j + 1) - Δ j = 0 ∨ Δ (j + 1) - Δ j = 2 ∨ Δ (j + 1) - Δ j = -2 := by
      intro j
      dsimp [Δ]
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
        cases g₁ j <;> cases g₂ j <;> simp [stepInt] <;> omega
    set j := ⌊(r : ℝ)⌋₊
    have hj_le : (j : ℝ) ≤ (r : ℝ) := Nat.floor_le r.coe_nonneg
    have hr_le : (r : ℝ) ≤ (j : ℝ) + 1 := le_of_lt (Nat.lt_floor_add_one (r : ℝ))
    have hlin : (1 - ((r : ℝ) - (j : ℝ))) * (Δ j : ℝ) + ((r : ℝ) - (j : ℝ)) * (Δ (j + 1) : ℝ) = 0 := by
      have h1 := gridPosReal_Icc g₁ j hj_le hr_le
      have h2 := gridPosReal_Icc g₂ j hj_le hr_le
      change (s₁ : ℝ) * gridPosReal g₁ r = 2 + (s₂ : ℝ) * gridPosReal g₂ r at hreq
      rw [h1, h2] at hreq
      dsimp [Δ]
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, stepInt_cast]
      linarith
    have hθ0 : 0 ≤ (r : ℝ) - (j : ℝ) := by linarith
    have hθ1 : (r : ℝ) - (j : ℝ) ≤ 1 := by linarith
    have hex_le0 : ∃ m ≤ N, Δ m ≤ 0 := by
      by_cases hΔj : Δ j ≤ 0
      · have hjN : j ≤ N := by
          have : (j : ℝ) ≤ (N : ℝ) := le_trans hj_le (by exact_mod_cast hrN)
          exact_mod_cast this
        exact ⟨j, hjN, hΔj⟩
      · push Not at hΔj
        have hθ_pos : 0 < (r : ℝ) - (j : ℝ) := by
          by_contra h0
          have h0' : (r : ℝ) - (j : ℝ) = 0 := le_antisymm (not_lt.mp h0) hθ0
          rw [h0'] at hlin
          have hΔj_pos : (0 : ℝ) < (Δ j : ℝ) := by exact_mod_cast hΔj
          linarith
        have hΔj1_le : Δ (j + 1) ≤ 0 := by
          by_contra hpos
          push Not at hpos
          have h1pos : (0 : ℝ) < (Δ j : ℝ) := by exact_mod_cast hΔj
          have h2pos : (0 : ℝ) < (Δ (j + 1) : ℝ) := by exact_mod_cast hpos
          nlinarith
        have hj1N : j + 1 ≤ N := by
          have hr_gt : (j : ℝ) < (r : ℝ) := by linarith
          have hj_lt_N : (j : ℝ) < (N : ℝ) := lt_of_lt_of_le hr_gt (by exact_mod_cast hrN)
          have hj_lt_N' : j < N := by exact_mod_cast hj_lt_N
          omega
        exact ⟨j + 1, hj1N, hΔj1_le⟩
    obtain ⟨m, hmN, hΔm⟩ := hex_le0
    suffices ∀ m, Δ m ≤ 0 → ∃ k ≤ m, Δ k = 0 by
      obtain ⟨k, hkm, hΔk⟩ := this m hΔm
      exact ⟨k, le_trans hkm hmN, by dsimp [Δ] at hΔk; omega⟩
    intro m'
    induction m' with
    | zero => intro h0; omega
    | succ m' ih =>
      intro hle'
      by_cases hprev : Δ m' ≤ 0
      · obtain ⟨k, hkm, hk0⟩ := ih hprev
        exact ⟨k, Nat.le_succ_of_le hkm, hk0⟩
      · have hpm_ge2 : Δ m' ≥ 2 := by
          have hev := hΔ_even m'
          omega
        have hst := hΔ_step m'
        have hzero : Δ (m' + 1) = 0 := by omega
        exact ⟨m' + 1, le_rfl, hzero⟩
  · rintro ⟨k, hkN, hk⟩
    have h1 := orientedMeetingTime_le_of_eq ((heq_cast k).mpr hk)
    exact le_trans h1 (by exact_mod_cast hkN)

/-! ## Finite-Horizon Directed-Line Lower-Bound Matrices (`A4`, `C4`) -/

/-- The `idx`-th length-`n` binary prefix starting with `+1` (`true`), for `0 ≤ idx < 2^(n-1)`.
Step `0` is `true`, and for `1 ≤ k < n`, step `k` is bit `(n - 1 - k)` of `idx`. -/
def dirPrefixOfNat (n idx : ℕ) : Fin n → Bool :=
  fun k => if k.1 = 0 then true else Nat.beq (Nat.mod (Nat.div idx (Nat.pow 2 (n - 1 - k.1))) 2) 1

/-- Line-reversed length-`n` prefix starting with `-1` (`false`). -/
def dirPrefixNeg (n idx : ℕ) : Fin n → Bool :=
  fun k => !(dirPrefixOfNat n idx k)

/-- Integer position of a finite prefix `g : Fin n → Bool` at step `t ≤ n`. -/
def prefixIntPos {n : ℕ} (g : Fin n → Bool) : ℕ → ℤ
  | 0 => 0
  | t + 1 => prefixIntPos g t + if h : t < n then stepInt (g ⟨t, h⟩) else 0

/-- Exact integer quantity `2 * U + d_rem` for one directed-line placement
(Player I at `0` following `g₁`, Player II at `2` following `g₂` for `n` steps):
returns `2 * t` if they first meet at `t ∈ {1..n}`, else `2 * n + (2 + P₂(n) - P₁(n))`. -/
def dirHalfNat (n : ℕ) (g₁ g₂ : Fin n → Bool) : ℕ :=
  let rec go (t : ℕ) (p₁ p₂ : ℤ) : ℕ :=
    if h : t < n then
      let p₁' := p₁ + stepInt (g₁ ⟨t, h⟩)
      let p₂' := p₂ + stepInt (g₂ ⟨t, h⟩)
      if p₁' = 2 + p₂' then 2 * (t + 1)
      else go (t + 1) p₁' p₂'
    else
      (2 * (n : ℤ) + 2 + p₂ - p₁).toNat
  termination_by n - t
  go 0 0 0

/-- `4 * A_{i, j}` block of `4 * L_n^{dir}` (same starting direction `+1`, diagonal `4 * n`). -/
def dirA4 (n : ℕ) (i j : Fin (2 ^ (n - 1))) : ℕ :=
  if i = j then 4 * n
  else dirHalfNat n (dirPrefixOfNat n i.1) (dirPrefixOfNat n j.1) +
       dirHalfNat n (dirPrefixOfNat n j.1) (dirPrefixOfNat n i.1)

/-- `4 * C_{i, j}` block of `4 * L_n^{dir}` (opposite starting directions `+1` vs `-1`). -/
def dirC4 (n : ℕ) (i j : Fin (2 ^ (n - 1))) : ℕ :=
  dirHalfNat n (dirPrefixOfNat n i.1) (dirPrefixNeg n j.1) +
  dirHalfNat n (dirPrefixNeg n j.1) (dirPrefixOfNat n i.1)

end AlpernRendezvous
