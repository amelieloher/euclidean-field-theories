module

public import SigmaModel.Statements.Hist.Inverse
public import SigmaModel.Statements.Hist.Law
public import SigmaModel.Statements.Hist.Log
public import SigmaModel.Statements.Hist.Rates
import SigmaModel.Proofs.Hist.InverseSupport.Main
import SigmaModel.Proofs.Hist.Normalisation.Proof
import SigmaModel.Proofs.Hist.WordCount.Proof
import SigmaModel.Proofs.Hist.BirthRates.Closed.HistoryWordSum
import SigmaModel.Proofs.Hist.Moments.Closed.HistoryMoments
import SigmaModel.Proofs.Hist.Insertion.TestBound

/-!
# `HistoryInsertionSmallness` (u.hist.insertjets/moment, P2:L2228–2241)

The square of the pointwise bound of the test is dominated by the one-site moment functions of
`HistoryMoments`: the growth of the energy jets is bounded through the member which moves each
differentiated block, and the event that a member meets the neighbourhood of radius `⌈b⌉` by
the moments on the sites of that neighbourhood. No Hölder inequality is needed. The inputs are
`HistoryNormalisation`, `HistoryInverseSupport`, `HistoryWordCount`, `HistoryWordSum` and
`HistoryMoments`.
-/

public section

open MeasureTheory Filter Set SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal Topology

namespace SigmaModel

namespace HistoryInsertionSmallness

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem historyReference_finite (hj : ∀ j, (d.rules j).Normalized) :
    IsFiniteMeasure (historyReference (rules := d.rules) (budget := d.budget) d.cap) := by
  have hmark : ∀ (s : Shape J d.budget) (i : Fin s.2.1.val),
      IsFiniteMeasure (markReference (rules := d.rules) s i) := by
    intro s i
    have := (hj (s.2.2 i).1).1
    unfold markReference
    split <;> infer_instance
  have hprio : IsFiniteMeasure priorityReference := by
    unfold priorityReference
    exact isFiniteMeasure_restrict.mpr (by simp)
  have hword : IsFiniteMeasure (wordReference (rules := d.rules) (budget := d.budget)) := by
    rw [wordReference, Measure.sum_fintype]
    refine ⟨?_⟩
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr fun s _ => measure_lt_top _ _
  unfold historyReference
  infer_instance

/-- The one-site term of a member in `StepData.moment`. -/
private noncomputable def memberWeight (p : ℝ) (x : Site R R) (g : d.Word) : ℝ :=
  if x ∈ g.sites then Real.exp (p * (g.1.count + setDiameter g.sites)) else 0

/-- The integrand of `StepData.moment`. -/
private noncomputable def momentFn (p : ℝ) (x : Site R R) (γ : d.Collection) : ℝ :=
  (∑ j ∈ members γ, match γ j with
    | Sum.inl _ => 0
    | Sum.inr g => if x ∈ g.sites then Real.exp (p * (g.1.count + setDiameter g.sites))
      else 0) ^ p

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [LinearOrder J] [NeZero R] in
private theorem momentFn_eq (p : ℝ) (x : Site R R) (γ : d.Collection) :
    momentFn p x γ = (∑ j, Sum.elim (fun _ => 0) (memberWeight p x) (γ j)) ^ p := by
  unfold momentFn
  congr 1
  refine (Finset.sum_congr rfl fun j _ => ?_).trans
    (Finset.sum_subset (Finset.subset_univ (members γ)) fun j _ hj => ?_)
  · rcases γ j with u | g <;> rfl
  · rcases h : γ j with u | g
    · rfl
    · exact absurd (by simp [members, h]) hj

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
private theorem memberWeight_nonneg (p : ℝ) (x : Site R R) (g : d.Word) :
    0 ≤ memberWeight p x g := by
  unfold memberWeight
  split_ifs
  exacts [(Real.exp_pos _).le, le_rfl]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [LinearOrder J] [NeZero R] in
private theorem momentSum_nonneg (p : ℝ) (x : Site R R) (γ : d.Collection) :
    0 ≤ ∑ j, Sum.elim (fun _ => 0) (memberWeight p x) (γ j) := by
  refine Finset.sum_nonneg fun j _ => ?_
  rcases γ j with u | g
  exacts [le_rfl, memberWeight_nonneg _ _ _]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [LinearOrder J] [NeZero R] in
private theorem momentFn_nonneg (p : ℝ) (x : Site R R) (γ : d.Collection) :
    0 ≤ momentFn p x γ := by
  rw [momentFn_eq]
  exact Real.rpow_nonneg (momentSum_nonneg _ _ _) _

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [LinearOrder J] in
private theorem momentFn_integrable {p : ℝ} (hp : 0 ≤ p) (x : Site R R)
    (μ : Measure d.Collection) [IsFiniteMeasure μ] : Integrable (momentFn p x) μ := by
  have hf : Measurable (memberWeight (d := d) p x) := by
    refine measurable_of_shape fun g g' hgg => ?_
    have hsit : g.sites = g'.sites := by
      simp only [Word.sites]
      rw [hgg]
    simp only [memberWeight, hsit, hgg]
  have he : momentFn (d := d) p x =
      fun γ => (∑ j, Sum.elim (fun _ => 0) (memberWeight p x) (γ j)) ^ p :=
    funext (momentFn_eq p x)
  have hmeas : Measurable (momentFn (d := d) p x) := by
    rw [he]
    refine Measurable.pow_const (Finset.measurable_fun_sum _ fun j _ => ?_) p
    exact (measurable_const.sumElim hf).comp (measurable_pi_apply j)
  set K : ℝ := Real.exp (p * (d.budget + setDiameter (Finset.univ : Finset (Site R R))))
    with hK
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((Fintype.card J * K) ^ p)
    (ae_of_all _ fun γ => ?_)
  rw [Real.norm_of_nonneg (momentFn_nonneg _ _ _), momentFn_eq]
  refine Real.rpow_le_rpow (momentSum_nonneg _ _ _) ?_ hp
  have hterm : ∀ j, Sum.elim (fun _ => 0) (memberWeight p x) (γ j) ≤ K := by
    intro j
    rcases γ j with u | g
    · exact (Real.exp_pos _).le
    · change memberWeight p x g ≤ K
      unfold memberWeight
      split_ifs
      swap
      · exact (Real.exp_pos _).le
      rw [hK, Real.exp_le_exp]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hp
      · exact_mod_cast count_le_budget g
      · refine Nat.cast_le.2 (Finset.sup_le fun a _ => Finset.sup_le fun b _ => ?_)
        exact (Finset.le_sup (f := fun b => siteDist a b) (Finset.mem_univ b)).trans
          (Finset.le_sup (f := fun a => Finset.univ.sup fun b => siteDist a b)
            (Finset.mem_univ a))
  refine (Finset.sum_le_sum fun j _ => hterm j).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [LinearOrder J] [NeZero R] in
/-- A member through `x` is dominated by the moment function. -/
private theorem le_momentFn {p a : ℝ} (hp : 1 ≤ p) (hap : a ≤ p) {x : Site R R}
    {γ : d.Collection} {j : J} {g : d.Word} (hj : γ j = Sum.inr g) (hx : x ∈ g.sites) :
    1 ≤ momentFn p x γ ∧ Real.exp (a * g.1.count) ≤ momentFn p x γ := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hsingle : memberWeight p x g ≤ ∑ j, Sum.elim (fun _ => 0) (memberWeight p x) (γ j) := by
    have h := Finset.single_le_sum (f := fun j => Sum.elim (fun _ => 0) (memberWeight p x) (γ j))
      (fun i _ => by
        rcases γ i with u | g'
        exacts [le_rfl, memberWeight_nonneg _ _ _]) (Finset.mem_univ j)
    simpa only [hj, Sum.elim_inr] using h
  have hw : memberWeight p x g = Real.exp (p * (g.1.count + setDiameter g.sites)) :=
    ite_eq_left hx
  have h1 : 1 ≤ memberWeight p x g := by
    rw [hw]
    exact Real.one_le_exp (by positivity)
  have hle : memberWeight p x g ≤ momentFn p x γ := by
    rw [momentFn_eq]
    refine hsingle.trans ?_
    exact Real.self_le_rpow_of_one_le (h1.trans hsingle) hp
  refine ⟨h1.trans hle, le_trans ?_ hle⟩
  rw [hw, Real.exp_le_exp]
  refine mul_le_mul hap ?_ (Nat.cast_nonneg _) hp0
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The growth of the jets is dominated by the moments at the differentiated blocks. -/
private theorem growth_le_moments (hloc : ∀ j, (d.rules j).Local) {Λ p : ℝ} (hΛ : 1 ≤ Λ)
    (hp : 1 ≤ p) (hΛp : 1458 * Real.log Λ ≤ p) {I : Fin m → X ⊕ Y} (hm : m ≤ 9)
    (hm1 : 1 ≤ m) {γ : d.Collection} (hγ : Collection.Valid d.cap γ) :
    Λ ^ (162 * jetLoad I γ) ≤ 1 + ∑ x ∈ jetBlocks d I, momentFn p x γ := by
  have hne : (jetBlocks d I).Nonempty :=
    ⟨d.blockOf (I ⟨0, hm1⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (jetBlocks d I) (load γ) hne
  have hload : jetLoad I γ ≤ 9 * load γ x := by
    refine (Finset.sum_le_sum hmax).trans ?_
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_jetBlocks_le I).trans hm)
  have hsum : momentFn p x γ ≤ ∑ x ∈ jetBlocks d I, momentFn p x γ :=
    Finset.single_le_sum (f := fun x => momentFn p x γ) (fun _ _ => momentFn_nonneg _ _ _) hx
  have h0 : 0 ≤ ∑ x ∈ jetBlocks d I, momentFn p x γ :=
    Finset.sum_nonneg fun _ _ => momentFn_nonneg _ _ _
  refine (pow_le_pow_right₀ hΛ (Nat.mul_le_mul_left 162 hload)).trans ?_
  rcases eq_or_ne (load γ x) 0 with h | h
  · rw [h]
    simpa using h0
  obtain ⟨j, g, hj, hog, hg⟩ := load_slot hloc hγ x h
  have hxs : x ∈ g.sites := moving_subset_sites hloc g (hγ.1 j g hj).1 hog
  have h1 := (le_momentFn hp hΛp hj hxs).2
  have he : Λ ^ (162 * (9 * load γ x)) = Real.exp (1458 * Real.log Λ * g.1.count) := by
    rw [hg, show 1458 * Real.log Λ * (g.1.count : ℝ) =
      ((162 * (9 * g.1.count) : ℕ) : ℝ) * Real.log Λ by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans_le hΛ)]
  rw [he]
  linarith

omit [Fintype X] [Fintype Y] [NeZero R] [DecidableEq X] [DecidableEq Y] [Fintype J]
  [LinearOrder J] in
private theorem card_ball_le [NeZero R] (x : Site R R) (r : ℕ) :
    (Compact.ball x r).card ≤ (2 * r + 1) ^ 2 := by
  unfold Compact.ball square
  refine Finset.card_image_le.trans ?_
  simp [pow_two]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] in
private theorem card_nearSites_le {I : Fin m → X ⊕ Y} (hm : m ≤ 9) (hb : 1 ≤ d.b) :
    ((nearSites d I).card : ℝ) ≤ 234 * d.b ^ 2 := by
  have hS : (jetBlocks d I).card ≤ 9 := (card_jetBlocks_le I).trans hm
  have h : (nearSites d I).card ≤ 9 + 9 * (2 * ⌈d.b⌉₊ + 1) ^ 2 := by
    refine (Finset.card_union_le _ _).trans (add_le_add hS ?_)
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun x _ =>
      card_ball_le x ⌈d.b⌉₊).trans ?_)
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hS
  have hc : (⌈d.b⌉₊ : ℝ) ≤ d.b + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have h' : ((nearSites d I).card : ℝ) ≤ 9 + 9 * (2 * (⌈d.b⌉₊ : ℝ) + 1) ^ 2 := by
    exact_mod_cast h
  have h5 : (2 * (⌈d.b⌉₊ : ℝ) + 1) ^ 2 ≤ (5 * d.b) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h1 : (1 : ℝ) ≤ d.b ^ 2 := one_le_pow₀ hb
  nlinarith

/-- The threshold: the logarithmic jet exponent and the fixed growth are absorbed by the drop,
and the one-site word sum is at most one. -/
private theorem threshold (Bc : ℝ) (Qc : ℕ) (K Bs : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∀ᶠ b in atTop, logarithmic Bc Qc b + K ≤ c₀ / 2 * b ∧
      Bs * Real.exp (-(c₀ / 2) * b / 2) ≤ 1 := by
  have h1 : Tendsto (fun b : ℝ => (1 + Real.log b) ^ Qc / b) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop (Real.exp (-1)) 0 Qc
      (Real.exp_pos _).ne').comp (tendsto_id.const_mul_atTop (Real.exp_pos 1))
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with b hb
    have he : Real.exp (-1) * (Real.exp 1 * b) = b := by
      rw [← mul_assoc, ← Real.exp_add]
      simp
    change Real.log (Real.exp 1 * b) ^ Qc / (Real.exp (-1) * (Real.exp 1 * b) + 0) = _
    rw [he, add_zero, Real.log_mul (Real.exp_pos 1).ne' hb.ne', Real.log_exp]
  have h2 : Tendsto (fun b : ℝ => Bc * ((1 + Real.log b) ^ Qc / b) + K / b) atTop (𝓝 0) := by
    simpa using (h1.const_mul Bc).add (tendsto_id.const_div_atTop K)
  have h3 : Tendsto (fun b : ℝ => Bs * Real.exp (-(c₀ / 2) * b / 2)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (show 0 < c₀ / 4 by positivity))
    have h' := h.const_mul Bs
    rw [mul_zero] at h'
    refine h'.congr fun b => ?_
    change Bs * Real.exp (-(c₀ / 4 * b)) = _
    congr 2
    ring
  filter_upwards [h2.eventually_le_const (show (0 : ℝ) < c₀ / 2 by positivity),
    h3.eventually_le_const zero_lt_one, eventually_gt_atTop 0] with b hb2 hb3 hb0
  refine ⟨?_, hb3⟩
  have h := mul_le_mul_of_nonneg_right hb2 hb0.le
  have he : (Bc * ((1 + Real.log b) ^ Qc / b) + K / b) * b =
      logarithmic Bc Qc b + K := by
    unfold logarithmic
    field_simp
  linarith

/-- A fixed power is absorbed by half of the exponential rate. -/
private theorem pow_absorb (N : ℕ) {e b : ℝ} (he : 0 < e) (hb : 0 ≤ b) :
    b ^ N * Real.exp (-e * b) ≤ N.factorial / (e / 2) ^ N * Real.exp (-(e / 2) * b) := by
  have he2 : 0 < e / 2 := by positivity
  have h := Real.pow_div_factorial_le_exp (e / 2 * b) (mul_nonneg he2.le hb) N
  have hN : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have h' : b ^ N ≤ N.factorial / (e / 2) ^ N * Real.exp (e / 2 * b) := by
    rw [div_le_iff₀ hN, mul_pow] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos he2 _)]
    linarith
  refine (mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  ring_nf

/-- The square of the test is dominated by the moment functions at the differentiated blocks
and at the sites near them. -/
private theorem sq_test_le {C c₀ cPath α M β₀ p u : ℝ} {P sStar : ℕ} {r : State X Y n}
    (hp : PointData d C P c₀ cPath α sStar M β₀ r) {E permitted : Set d.Word}
    {I : Fin m → X ⊕ Y} {v : Fin m → Amb n} (hI : admissibleJet I) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hsum : β₀ + Real.exp (-α * d.b) ≤ u) (hp1 : 1 ≤ p)
    (hpΛ : 1458 * Real.log (growth C) ≤ p) {γ : d.Collection} (ha : d.active E r γ) :
    |insertionTest d E permitted r I v γ| ^ 2 ≤
      2 * (testConst C * d.b ^ (9 * (P + 1))) ^ 2 *
        (u ^ 2 * (1 + ∑ x ∈ jetBlocks d I, momentFn p x γ) +
          ∑ y ∈ nearSites d I, momentFn p y γ + ∑ x ∈ jetBlocks d I, momentFn p x γ) := by
  classical
  have hC : 1 ≤ C := hp.rules.positive.1
  have hb : 0 ≤ d.b := zero_le_one.trans hp.rules.positive.2.1
  have hΛ := one_le_growth hC
  have hT := testConst_nonneg (zero_le_one.trans hC)
  have hm : 1 ≤ m := hI.1
  have hm9 : m ≤ 9 := by rcases hI.2 with h | h <;> omega
  have h := test_le (E := E) (permitted := permitted) hp hI hv ha
  set A : ℝ := testConst C * d.b ^ (9 * (P + 1)) with hA
  set S := jetBlocks d I with hS
  set T := nearSites d I with hTT
  set χ : ℝ := if Meets I γ then 1 else 0 with hχ
  have hχ2 : χ ^ 2 = χ := by
    rw [hχ]
    split_ifs <;> norm_num
  set W : ℝ := growth C ^ (81 * jetLoad I γ) with hW
  have hW1 : 1 ≤ W := one_le_pow₀ hΛ
  have hA0 : 0 ≤ A := mul_nonneg hT (pow_nonneg hb _)
  have h' : |insertionTest d E permitted r I v γ| ≤ A * W * (u + χ) :=
    h.trans (mul_le_mul_of_nonneg_left (add_le_add hsum le_rfl)
      (mul_nonneg hA0 (zero_le_one.trans hW1)))
  have h2 : (u + χ) ^ 2 ≤ 2 * (u ^ 2 + χ) := by
    have := sq_nonneg (u - χ)
    nlinarith
  have hW2 : W ^ 2 ≤ 1 + ∑ x ∈ S, momentFn p x γ := by
    have h := growth_le_moments hp.rules.locality hΛ hp1 hpΛ (I := I) hm9 hm ha.2.1
    rw [hW, ← pow_mul]
    rwa [show 81 * jetLoad I γ * 2 = 162 * jetLoad I γ by ring]
  have hVS : 0 ≤ ∑ x ∈ S, momentFn p x γ := Finset.sum_nonneg fun _ _ => momentFn_nonneg _ _ _
  have hVT : 0 ≤ ∑ y ∈ T, momentFn p y γ := Finset.sum_nonneg fun _ _ => momentFn_nonneg _ _ _
  have hχW : χ * W ^ 2 ≤ ∑ y ∈ T, momentFn p y γ + ∑ x ∈ S, momentFn p x γ := by
    rw [hχ]
    split_ifs with hmeet
    swap
    · rw [zero_mul]
      exact add_nonneg hVT hVS
    obtain ⟨y, hy, g, hg, hyg⟩ := hmeet
    obtain ⟨j, hj⟩ := mem_memberList.1 hg
    have h1 : 1 ≤ momentFn p y γ := (le_momentFn hp1 le_rfl hj hyg).1
    have h2 : momentFn p y γ ≤ ∑ y ∈ T, momentFn p y γ :=
      Finset.single_le_sum (f := fun y => momentFn p y γ)
        (fun _ _ => momentFn_nonneg _ _ _) hy
    rw [one_mul]
    linarith
  refine (pow_le_pow_left₀ (abs_nonneg _) h' 2).trans ?_
  rw [mul_pow, mul_pow]
  refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg A) (sq_nonneg W))).trans ?_
  have h3 : u ^ 2 * W ^ 2 + χ * W ^ 2 ≤ u ^ 2 * (1 + ∑ x ∈ S, momentFn p x γ) +
      (∑ y ∈ T, momentFn p y γ + ∑ x ∈ S, momentFn p x γ) :=
    add_le_add (mul_le_mul_of_nonneg_left hW2 (sq_nonneg u)) hχW
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * A ^ 2 by positivity)
  linear_combination h4

/-- The integral of the square of the test, from the pointwise bound and the moments. -/
private theorem square_integral_le {C c₀ cPath α M β₀ Bs Bm cm p : ℝ} {P sStar : ℕ}
    {r : State X Y n} (hp : PointData d C P c₀ cPath α sStar M β₀ r)
    {E permitted : Set d.Word} {I : Fin m → X ⊕ Y} {v : Fin m → Amb n}
    (hI : admissibleJet I) (hv : ∀ i, ‖v i‖ ≤ 1) (hBs : 0 ≤ Bs)
    (hβ : β₀ ≤ Bs * Real.exp (-(c₀ / 2) * d.b / 2)) (hp1 : 1 ≤ p)
    (hpΛ : 1458 * Real.log (growth C) ≤ p) (hBm : 0 ≤ Bm) (hcm : 0 < cm)
    (hmom : ∀ x : Site R R, d.moment E r x p ≤ Bm * Real.exp (-cm * d.b))
    [IsProbabilityMeasure (d.π E r)] (hact : ∀ᵐ γ ∂d.π E r, d.active E r γ) :
    (∫ γ, |insertionTest d E permitted r I v γ| ^ 2 ∂d.π E r) ≤
      2 * testConst C ^ 2 * ((Bs + 1) ^ 2 * (1 + 9 * Bm) + 243 * Bm) *
        (d.b ^ (18 * (P + 1) + 2) * Real.exp (-min (2 * min (c₀ / 4) α) cm * d.b)) := by
  classical
  have hC : 1 ≤ C := hp.rules.positive.1
  have hb1 : 1 ≤ d.b := hp.rules.positive.2.1
  have hb : 0 ≤ d.b := zero_le_one.trans hb1
  have hΛ := one_le_growth hC
  have hT := testConst_nonneg (zero_le_one.trans hC)
  have hm : 1 ≤ m := hI.1
  have hm9 : m ≤ 9 := by rcases hI.2 with h | h <;> omega
  set c₁ : ℝ := min (c₀ / 4) α with hc₁
  set e : ℝ := min (2 * c₁) cm with he
  set S := jetBlocks d I with hS
  set T := nearSites d I with hTT
  set A : ℝ := testConst C * d.b ^ (9 * (P + 1)) with hA
  set u : ℝ := (Bs + 1) * Real.exp (-c₁ * d.b) with hu
  set V : Site R R → d.Collection → ℝ := fun x γ => momentFn p x γ with hV
  have hVi : ∀ x, Integrable (V x) (d.π E r) := fun x =>
    momentFn_integrable (zero_le_one.trans hp1) x _
  set G : d.Collection → ℝ := fun γ =>
    2 * A ^ 2 * (u ^ 2 * (1 + ∑ x ∈ S, V x γ) + ∑ y ∈ T, V y γ + ∑ x ∈ S, V x γ) with hG
  have hsumi : ∀ Q : Finset (Site R R), Integrable (fun γ => ∑ x ∈ Q, V x γ) (d.π E r) :=
    fun Q => integrable_finsetSum _ fun x _ => hVi x
  have hGi : Integrable G (d.π E r) :=
    (((((integrable_const 1).add (hsumi S)).const_mul (u ^ 2)).add (hsumi T)).add
      (hsumi S)).const_mul _
  have hsum : β₀ + Real.exp (-α * d.b) ≤ u := by
    have h1 : Real.exp (-(c₀ / 2) * d.b / 2) ≤ Real.exp (-c₁ * d.b) := by
      rw [Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_right (min_le_left (c₀ / 4) α) hb
      rw [← hc₁] at this
      linarith
    have h2 : Real.exp (-α * d.b) ≤ Real.exp (-c₁ * d.b) := by
      rw [Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) hb
    rw [hu, add_mul, one_mul]
    exact add_le_add (hβ.trans (mul_le_mul_of_nonneg_left h1 hBs)) h2
  have hle : ∀ᵐ γ ∂d.π E r, |insertionTest d E permitted r I v γ| ^ 2 ≤ G γ := by
    filter_upwards [hact] with γ ha
    exact sq_test_le hp hI hv hsum hp1 hpΛ ha
  refine (integral_mono_of_nonneg (ae_of_all _ fun γ => sq_nonneg _) hGi hle).trans ?_
  set μ : ℝ := Bm * Real.exp (-cm * d.b) with hμ
  have hμ0 : 0 ≤ μ := mul_nonneg hBm (Real.exp_pos _).le
  have hVle : ∀ x, ∫ γ, V x γ ∂d.π E r ≤ μ := fun x => hmom x
  have hsumle : ∀ Q : Finset (Site R R), ∫ γ, ∑ x ∈ Q, V x γ ∂d.π E r ≤ Q.card * μ := by
    intro Q
    rw [integral_finsetSum _ fun x _ => hVi x]
    refine (Finset.sum_le_sum fun x _ => hVle x).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hint : ∫ γ, G γ ∂d.π E r = 2 * A ^ 2 *
      (u ^ 2 * (1 + ∫ γ, ∑ x ∈ S, V x γ ∂d.π E r) +
        (∫ γ, ∑ y ∈ T, V y γ ∂d.π E r) + ∫ γ, ∑ x ∈ S, V x γ ∂d.π E r) := by
    have h1 : Integrable (fun γ => u ^ 2 * (1 + ∑ x ∈ S, V x γ)) (d.π E r) :=
      ((integrable_const 1).add (hsumi S)).const_mul (u ^ 2)
    have h2 : Integrable (fun γ => u ^ 2 * (1 + ∑ x ∈ S, V x γ) + ∑ y ∈ T, V y γ)
        (d.π E r) := h1.add (hsumi T)
    rw [hG]
    rw [integral_const_mul, integral_add h2 (hsumi S), integral_add h1 (hsumi T),
      integral_const_mul, integral_add (integrable_const 1) (hsumi S), integral_const,
      probReal_univ, one_smul]
  rw [hint]
  have hScard : (S.card : ℝ) ≤ 9 := by exact_mod_cast (card_jetBlocks_le I).trans hm9
  have hTcard : (T.card : ℝ) ≤ 234 * d.b ^ 2 := card_nearSites_le hm9 hb1
  have hS9 : ∫ γ, ∑ x ∈ S, V x γ ∂d.π E r ≤ 9 * μ :=
    (hsumle S).trans (mul_le_mul_of_nonneg_right hScard hμ0)
  have hT9 : ∫ γ, ∑ y ∈ T, V y γ ∂d.π E r ≤ 234 * d.b ^ 2 * μ :=
    (hsumle T).trans (mul_le_mul_of_nonneg_right hTcard hμ0)
  have hb2 : (1 : ℝ) ≤ d.b ^ 2 := one_le_pow₀ hb1
  have hμB : μ ≤ Bm := by
    refine mul_le_of_le_one_right hBm ?_
    rw [Real.exp_le_one_iff, neg_mul, neg_nonpos]
    positivity
  have hE1 : u ^ 2 ≤ (Bs + 1) ^ 2 * Real.exp (-e * d.b) := by
    have h : Real.exp (-c₁ * d.b) ^ 2 ≤ Real.exp (-e * d.b) := by
      rw [sq, ← Real.exp_add, Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_right (min_le_left (2 * c₁) cm) hb
      rw [← he] at this
      linarith
    rw [hu, mul_pow]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have hE2 : μ ≤ Bm * Real.exp (-e * d.b) := by
    refine mul_le_mul_of_nonneg_left ?_ hBm
    rw [Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) hb
  have hmain : u ^ 2 * (1 + ∫ γ, ∑ x ∈ S, V x γ ∂d.π E r) +
      (∫ γ, ∑ y ∈ T, V y γ ∂d.π E r) + (∫ γ, ∑ x ∈ S, V x γ ∂d.π E r) ≤
      ((Bs + 1) ^ 2 * (1 + 9 * Bm) + 243 * Bm) * (d.b ^ 2 * Real.exp (-e * d.b)) := by
    have h1 : u ^ 2 * (1 + ∫ γ, ∑ x ∈ S, V x γ ∂d.π E r) ≤
        (Bs + 1) ^ 2 * Real.exp (-e * d.b) * (1 + 9 * Bm) := by
      refine mul_le_mul hE1 (add_le_add le_rfl (hS9.trans (by linarith))) ?_
        (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      exact add_nonneg zero_le_one (integral_nonneg fun γ =>
        Finset.sum_nonneg fun _ _ => momentFn_nonneg _ _ _)
    have h2 : 234 * d.b ^ 2 * μ + 9 * μ ≤ 243 * d.b ^ 2 * (Bm * Real.exp (-e * d.b)) := by
      have h3 : 9 * μ ≤ 9 * d.b ^ 2 * μ :=
        mul_le_mul_of_nonneg_right (by linarith) hμ0
      have h4 := mul_le_mul_of_nonneg_left hE2 (show 0 ≤ 243 * d.b ^ 2 by positivity)
      linear_combination h3 + h4
    have h5 : (Bs + 1) ^ 2 * Real.exp (-e * d.b) * (1 + 9 * Bm) ≤
        (Bs + 1) ^ 2 * (1 + 9 * Bm) * (d.b ^ 2 * Real.exp (-e * d.b)) := by
      have h0 : 0 ≤ (Bs + 1) ^ 2 * (1 + 9 * Bm) * Real.exp (-e * d.b) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (Real.exp_pos _).le
      have h6 := le_mul_of_one_le_right h0 hb2
      linear_combination h6
    linear_combination h1 + h5 + hT9 + hS9 + h2
  refine (mul_le_mul_of_nonneg_left hmain (show 0 ≤ 2 * A ^ 2 by positivity)).trans_eq ?_
  have hpow : A ^ 2 = testConst C ^ 2 * d.b ^ (18 * (P + 1)) := by
    rw [hA, mul_pow, ← pow_mul, show 9 * (P + 1) * 2 = 18 * (P + 1) by ring]
  rw [hpow, pow_add d.b (18 * (P + 1)) 2]
  ring

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The one-site word sum of `HistoryWordSum` with `p = 0`, as a Bochner integral. -/
private theorem siteWeight_integral_le {c₀ β₀ : ℝ} (hβ : 0 ≤ β₀) (x : Site R R)
    (h : ∫⁻ g in {g : d.Word | x ∈ g.sites},
      ENNReal.ofReal (Real.exp (-(c₀ / 2) * d.b * g.1.count +
        0 * (g.1.count + setDiameter g.sites)))
      ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ≤ ENNReal.ofReal β₀) :
    ∫ g : d.Word, siteWeight c₀ x g
      ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ≤ β₀ := by
  have hmeas : Measurable (siteWeight (d := d) c₀ x) := by
    refine measurable_of_shape fun g g' hgg => ?_
    have hsit : g.sites = g'.sites := by
      simp only [Word.sites]
      rw [hgg]
    simp only [siteWeight, hsit, hgg]
  have hset : MeasurableSet {g : d.Word | x ∈ g.sites} := by
    have h1 : Measurable fun g : d.Word => if x ∈ g.sites then (1 : ℝ) else 0 := by
      refine measurable_of_shape fun g g' hgg => ?_
      have hsit : g.sites = g'.sites := by
        simp only [Word.sites]
        rw [hgg]
      simp only [hsit]
    convert h1 (measurableSet_singleton (1 : ℝ)) using 1
    ext g
    simp
  have hl : ∫⁻ g : d.Word, ENNReal.ofReal (siteWeight c₀ x g)
      ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ≤
      ENNReal.ofReal β₀ := by
    refine le_trans (le_of_eq ?_) h
    rw [← lintegral_indicator hset]
    refine lintegral_congr fun g => ?_
    by_cases hx : x ∈ g.sites
    · rw [Set.indicator_of_mem (show g ∈ {g : d.Word | x ∈ g.sites} from hx),
        siteWeight, ite_eq_left hx, zero_mul, add_zero]
    · rw [Set.indicator_of_notMem (show g ∉ {g : d.Word | x ∈ g.sites} from hx),
        siteWeight, ite_eq_right hx, ENNReal.ofReal_zero]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun g => siteWeight_nonneg _ _ _)
    hmeas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hβ hl

/-- The choice of the constants of the conclusion. -/
private theorem final_bound (N : ℕ) {F e b : ℝ} (hF : 0 ≤ F) (he : 0 < e) (hb : 0 ≤ b) :
    F * (b ^ N * Real.exp (-e * b)) ≤
      ((Real.sqrt (F * (N.factorial / (e / 2) ^ N)) + 1) * Real.exp (-(e / 4) * b)) ^ 2 := by
  have h0 : 0 ≤ F * (N.factorial / (e / 2) ^ N) :=
    mul_nonneg hF (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) _))
  have hsq : (Real.exp (-(e / 4) * b)) ^ 2 = Real.exp (-(e / 2) * b) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have hA : F * (N.factorial / (e / 2) ^ N) ≤
      (Real.sqrt (F * (N.factorial / (e / 2) ^ N)) + 1) ^ 2 := by
    have h1 := Real.sq_sqrt h0
    have h2 := Real.sqrt_nonneg (F * (N.factorial / (e / 2) ^ N))
    rw [add_sq, h1]
    linarith
  rw [mul_pow, hsq]
  refine (mul_le_mul_of_nonneg_left (pow_absorb N he hb) hF).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le

end HistoryInsertionSmallness

open HistoryInsertionSmallness in
/-- u.hist.insertjets/moment, P2:L2228–2241. -/
theorem HistoryInsertionSmallness.proof : HistoryInsertionSmallness.Stmt := by
  have hNorm := HistoryNormalisation.proof
  have hCount := HistoryWordCount.proof
  have hSum := HistoryWordSum.proof
  have hMom := HistoryMoments.proof
  intro n hn α hα C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨Bc, Qc, bc, -, -, hCnt⟩ := hCount n hn C P c₀ cPath hC hc₀ hcPath
  obtain ⟨Bs, bs, hBs, -, hS⟩ :=
    hSum n hn C P c₀ cPath hC hc₀ hcPath 0 (c₀ / 2) le_rfl (by positivity)
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = max 1 (1458 * Real.log (growth C)) := ⟨_, rfl⟩
  have hp1 : 1 ≤ p := hp ▸ le_max_left _ _
  have hpΛ : 1458 * Real.log (growth C) ≤ p := hp ▸ le_max_right _ _
  obtain ⟨Bm, cm, bm, hBm, hcm, -, hM⟩ :=
    hMom n hn α hα C P c₀ cPath sStar hC hc₀ hcPath p hp1
  obtain ⟨b₁, hb₁⟩ := eventually_atTop.1
    (threshold Bc Qc (729 * Real.log (growth C)) Bs hc₀)
  have he0 : 0 < min (2 * min (c₀ / 4) α) cm :=
    lt_min (mul_pos two_pos (lt_min (by positivity) hα)) hcm
  have hF : 0 ≤ 2 * testConst C ^ 2 * ((Bs + 1) ^ 2 * (1 + 9 * Bm) + 243 * Bm) :=
    mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
      (add_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith))
  refine ⟨Real.sqrt (2 * testConst C ^ 2 * ((Bs + 1) ^ 2 * (1 + 9 * Bm) + 243 * Bm) *
      ((18 * (P + 1) + 2).factorial /
        (min (2 * min (c₀ / 4) α) cm / 2) ^ (18 * (P + 1) + 2))) + 1,
    min (2 * min (c₀ / 4) α) cm / 4, max 1 (max b₁ (max bc (max bs bm))),
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos,
    div_pos he0 four_pos, le_max_left _ _, ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hd hs hi E hE r hr m I v hI hv
  simp only [max_le_iff] at hb
  obtain ⟨hb1, hbth, hbc, hbs, hbm⟩ := hb
  obtain ⟨-, -, -, -, -, hN'⟩ :=
    hNorm n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J d hd hs E hE
  obtain ⟨-, -, hprob, hact⟩ := hN' r hr
  have hfin := historyReference_finite (d := d) hd.normalized
  obtain ⟨hthr, hsmall⟩ := hb₁ d.b hbth
  have hβ0 : 0 ≤ Bs * Real.exp (-(c₀ / 2) * d.b / 2) := mul_nonneg hBs.le (Real.exp_pos _).le
  have hpoint : PointData d C P c₀ cPath α sStar (logarithmic Bc Qc d.b)
      (Bs * Real.exp (-(c₀ / 2) * d.b / 2)) r :=
    { rules := hd
      smooth := hs
      incoming := hi
      rate := hα.le
      base := hr
      drop := ((HistoryInverseSupport.proof n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J d
        hd hs).1) r hr
      finite := hfin
      weight := fun g hg k I' v' hk hv' =>
        ((hCnt R hR X Y J d hbc hd hs).2 g hg).2.2.2 r k I' v' hk hv'
      sum := fun x => siteWeight_integral_le hβ0 x (hS R hR X Y J d hbs hd hs x)
      absorb := hthr
      small := hsmall
      nonneg := hβ0 }
  have h := square_integral_le (E := E) (permitted := Set.univ) (p := p) (Bs := Bs) (Bm := Bm)
    (cm := cm) hpoint hI hv hBs.le le_rfl hp1 hpΛ hBm.le
    hcm (fun x => hM R hR X Y J d hbm hd hs hi E hE r hr x) hact
  exact h.trans (final_bound _ hF he0 (by linarith))

end SigmaModel
