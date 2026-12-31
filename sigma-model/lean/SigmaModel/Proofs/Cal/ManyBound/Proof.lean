module

public import SigmaModel.Proofs.Cal.ManyBound.Separation
public import SigmaModel.Proofs.Cal.ManyBound.UnionOfTwo
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# `CalManyBound.proof_of`, P2:L4780–4793
The simultaneous bound of `CalFailureMany`, from `CalFailureCount`. In each window where the run
on the union of the selections disagrees with the run on all labels we take the first N labels of
a failing path, where N is the radius divided by 32 times the patch radius. The pieces of
different windows are disjoint, the number of pieces of one window is at most the number of its
sites times the N-th power of the degree, and each label of a piece fails in one of two runs.
-/

public section

open MeasureTheory

namespace SigmaModel.CalManyBound

open Compact Hist

/-- For a large strength the patch radius is at most the strength, and the number of successors of
a label is small against the exponential of the strength. -/
theorem large_strength {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c) (P : ℕ) :
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b ≥ b₀, (⌈logarithmic C P b⌉₊ : ℝ) ≤ b ∧
      2 * (degree ⌈logarithmic C P b⌉₊ ⌊C⌋₊ : ℝ) ≤ Real.exp (c / 4 * b) := by
  have hC0 : 0 < C := one_pos.trans_le hC
  have h1 := (Real.isLittleO_pow_log_id_atTop (n := P)).def
    (show 0 < 1 / (2 * C * 2 ^ P) by positivity)
  have h2 := (isLittleO_pow_exp_pos_mul_atTop 2 (show 0 < c / 4 by positivity)).def
    (show 0 < 1 / (1682 * C) by positivity)
  have h3 : ∀ᶠ b : ℝ in Filter.atTop, (⌈logarithmic C P b⌉₊ : ℝ) ≤ b ∧
      2 * (degree ⌈logarithmic C P b⌉₊ ⌊C⌋₊ : ℝ) ≤ Real.exp (c / 4 * b) := by
    filter_upwards [h1, h2, Filter.eventually_ge_atTop (Real.exp 1)] with b h1 h2 hbe
    have hb0 : 0 < b := (Real.exp_pos 1).trans_le hbe
    have hlog : 1 ≤ Real.log b := (Real.le_log_iff_exp_le hb0).mpr hbe
    have hlog0 : 0 ≤ Real.log b := zero_le_one.trans hlog
    simp only [id, Real.norm_eq_abs, abs_of_pos hb0, abs_of_nonneg (pow_nonneg hlog0 P)] at h1
    rw [Real.norm_of_nonneg (sq_nonneg b), Real.norm_of_nonneg (Real.exp_pos _).le] at h2
    have hL : 1 ≤ logarithmic C P b :=
      one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by linarith))
    have hρL : (⌈logarithmic C P b⌉₊ : ℝ) ≤ 2 * logarithmic C P b := by
      have := Nat.ceil_lt_add_one (zero_le_one.trans hL)
      linarith
    have hρb : (⌈logarithmic C P b⌉₊ : ℝ) ≤ b := by
      have h4 : (1 + Real.log b) ^ P ≤ 2 ^ P * Real.log b ^ P := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by linarith) (by linarith) P
      have h5 : logarithmic C P b ≤ C * (2 ^ P * (1 / (2 * C * 2 ^ P) * b)) := by
        unfold logarithmic
        exact mul_le_mul_of_nonneg_left
          (h4.trans (mul_le_mul_of_nonneg_left h1 (by positivity))) hC0.le
      have h6 : C * (2 ^ P * (1 / (2 * C * 2 ^ P) * b)) = b / 2 := by field_simp
      linarith
    refine ⟨hρb, ?_⟩
    have hρ1 : (1 : ℝ) ≤ ⌈logarithmic C P b⌉₊ := hL.trans (Nat.le_ceil _)
    have hdeg : (degree ⌈logarithmic C P b⌉₊ ⌊C⌋₊ : ℝ) ≤ C * (29 * b) ^ 2 := by
      unfold degree
      push_cast
      refine mul_le_mul (Nat.floor_le hC0.le) ?_ (by positivity) hC0.le
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h7 : 1682 * C * b ^ 2 ≤ Real.exp (c / 4 * b) := by
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at h2
      linarith
    nlinarith
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp h3
  exact ⟨max B 1, le_max_right _ _, fun b hb => hB b ((le_max_left _ _).trans hb)⟩

/-- The arithmetic of the union bound for one window. -/
theorem window_bound {Δ K W N ρ radius : ℕ} {c b : ℝ} (hc : 0 < c)
    (hW : W ≤ K) (hρb : (ρ : ℝ) ≤ b) (hΔ : 2 * (Δ : ℝ) ≤ Real.exp (c / 4 * b))
    (hN : radius ≤ 64 * ρ * N) (hK : (K : ℝ) ≤ Real.exp (c / 512 * radius)) :
    ((W * Δ ^ N : ℕ) : ℝ) * (2 * Real.exp (-(c * b / 2))) ^ N ≤
      Real.exp (-(c / 512) * radius) := by
  have hb : 0 ≤ b := (Nat.cast_nonneg ρ).trans hρb
  have h1 : (Δ : ℝ) * (2 * Real.exp (-(c * b / 2))) ≤ Real.exp (-(c / 4 * b)) := by
    have h := mul_le_mul_of_nonneg_right hΔ (Real.exp_pos (-(c * b / 2))).le
    rw [← Real.exp_add] at h
    rw [show (Δ : ℝ) * (2 * Real.exp (-(c * b / 2))) =
      2 * Δ * Real.exp (-(c * b / 2)) by ring]
    refine h.trans_eq (congrArg _ ?_)
    ring
  have h2 : (radius : ℝ) ≤ 64 * (b * N) := by
    have h : (radius : ℝ) ≤ 64 * ρ * N := by exact_mod_cast hN
    have := mul_le_mul_of_nonneg_right hρb (Nat.cast_nonneg (α := ℝ) N)
    linarith
  have h3 : ((Δ : ℝ) * (2 * Real.exp (-(c * b / 2)))) ^ N ≤
      Real.exp (-(c / 256) * radius) := by
    refine (pow_le_pow_left₀ (by positivity) h1 N).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ c / 256 by positivity)
    linarith
  have hWK : (W : ℝ) ≤ Real.exp (c / 512 * radius) := (Nat.cast_le.mpr hW).trans hK
  rw [Nat.cast_mul, Nat.cast_pow, mul_assoc, ← mul_pow]
  refine (mul_le_mul hWK h3 (by positivity) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}

omit [DecidableEq X] [DecidableEq Y] in
/-- The union bound over the path pieces of the windows of I. -/
theorem union_bound (hr : RuleProperties d C P c₀ cPath) {G : Cal.Simulator d} (hG : G.Valid d)
    (hs : G.Spreads d) {κ : ℝ} (hκ : 0 ≤ κ)
    (count : ∀ T I : Finset J, I ⊆ T →
      (d.restrictedRunLaw T ∅).real {w | I ⊆ w.2.1.failures} ≤ Real.exp (-κ * I.card))
    {ρ K m radius N : ℕ} (h : Shape d ρ K) (hN : 1 ≤ N) (hρN : 16 * ρ * N ≤ radius)
    (A : Fin m → Finset (Site R R))
    (hdis : ∀ a b, a ≠ b → Disjoint (Compact.neighbourhood (A a) (3 * radius))
      (Compact.neighbourhood (A b) (3 * radius)))
    (I : Finset (Fin m)) :
    let S := Finset.univ.biUnion fun a => Cal.selectNear d (A a) radius
    (d.input.prod (Cal.seedLaw d)).real (⋂ a ∈ I, {z : State X Y n × Cal.Seeds d |
        ¬ d.Agree (A a) (Cal.simOutput d G Finset.univ z.1 z.2)
          (Cal.simOutput d G S z.1 z.2)}) ≤
      ∏ a ∈ I, ((((A a).card * degree ρ K ^ N : ℕ) : ℝ) *
        (2 * Real.exp (-(κ / 2))) ^ N) := by
  intro S
  have : SFinite d.input := sfinite_input
  have : IsProbabilityMeasure (Cal.seedLaw d) := probability_seedLaw hr
  have : IsFiniteMeasure d.input := by
    unfold StepData.input normalize
    refine ⟨?_⟩
    rw [Measure.smul_apply, smul_eq_mul]
    exact (ENNReal.inv_mul_le_one _).trans_lt ENNReal.one_lt_top
  set μ := d.input.prod (Cal.seedLaw d) with hμ
  set q := Real.exp (-(κ / 2)) with hq
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  let U : (I → List J) → Finset J := fun p => Finset.univ.biUnion fun a => (p a).toFinset
  let good := (Fintype.piFinset fun a : I => paths d (A a) N).filter
    fun p => (U p).card = N * I.card
  have hcover : ∀ᵐ z ∂μ, z ∈ (⋂ a ∈ I, {z : State X Y n × Cal.Seeds d |
        ¬ d.Agree (A a) (Cal.simOutput d G Finset.univ z.1 z.2)
          (Cal.simOutput d G S z.1 z.2)}) →
      z ∈ ⋃ p ∈ good, {z | U p ⊆ failed G Finset.univ z ∪ failed G S z} := by
    filter_upwards [ae_all_iff.mpr fun a => ae_witness hr hG hs Finset.univ S (A a)]
      with z hz hmem
    rw [Set.mem_iInter₂] at hmem
    have hpath : ∀ a : I, ∃ p ∈ paths d (A a) N, p.Nodup ∧ p.length = N ∧
        (∀ j ∈ p, j ∈ failed G Finset.univ z ∪ failed G S z) ∧
        ∀ j ∈ p, ∃ x ∈ A a, ∀ y ∈ (d.rules j).patch, siteDist x y ≤ 8 * ρ * N := by
      intro a
      have h8 : 8 * ρ * N ≤ radius :=
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))).trans hρN
      exact long_path h hN h8 (a : Fin m)
        (fun j hj => Finset.mem_biUnion.mpr ⟨(a : Fin m), Finset.mem_univ _, hj⟩)
        (hz a (hmem a a.2))
    choose p hp hnd hlen hF hnear using hpath
    have hdisj : ∀ a b : I, a ≠ b → Disjoint (p a).toFinset (p b).toFinset := by
      intro a b hab
      refine Finset.disjoint_left.mpr fun j hja hjb => hab (Subtype.ext ?_)
      rw [List.mem_toFinset] at hja hjb
      obtain ⟨x, hx, hxj⟩ := hnear a j hja
      obtain ⟨x', hx', hxj'⟩ := hnear b j hjb
      obtain ⟨y, hy⟩ := h.nonempty j
      refine far hdis hx hx' ?_
      have h1 := CompactLocalCentres.siteDist_triangle x y x'
      rw [siteDist_symm y x'] at h1
      have h2 := hxj y hy
      have h3 := hxj' y hy
      have e : 16 * ρ * N = 8 * ρ * N + 8 * ρ * N := by ring
      omega
    have hcard : (U p).card = N * I.card := by
      rw [Finset.card_biUnion fun a _ b _ hab => hdisj a b hab]
      rw [Finset.sum_congr rfl fun a _ => (List.toFinset_card_of_nodup (hnd a)).trans (hlen a),
        Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
    refine Set.mem_iUnion₂.mpr ⟨p, Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr hp, hcard⟩, fun j hj => ?_⟩
    obtain ⟨a, -, hja⟩ := Finset.mem_biUnion.mp hj
    exact hF a j (List.mem_toFinset.mp hja)
  have hterm : ∀ p ∈ good, μ.real {z | U p ⊆ failed G Finset.univ z ∪ failed G S z} ≤
      (2 * q) ^ (N * I.card) := by
    intro p hp
    rw [← (Finset.mem_filter.mp hp).2]
    exact union_of_two μ _ _ (Real.exp_pos _).le hq1
      (one_run hr hG count Finset.univ) (one_run hr hG count S) _
  have hgood : good.card ≤ ∏ a ∈ I, (A a).card * degree ρ K ^ N := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Fintype.card_piFinset, ← Finset.prod_coe_sort I fun a => (A a).card * degree ρ K ^ N]
    exact Finset.prod_le_prod fun a _ => card_paths h _ hN
  calc μ.real (⋂ a ∈ I, {z : State X Y n × Cal.Seeds d |
          ¬ d.Agree (A a) (Cal.simOutput d G Finset.univ z.1 z.2)
            (Cal.simOutput d G S z.1 z.2)})
      ≤ μ.real (⋃ p ∈ good, {z | U p ⊆ failed G Finset.univ z ∪ failed G S z}) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hcover)
    _ ≤ ∑ p ∈ good, μ.real {z | U p ⊆ failed G Finset.univ z ∪ failed G S z} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ good.card * (2 * q) ^ (N * I.card) := by
        rw [← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ hterm
    _ ≤ (∏ a ∈ I, (A a).card * degree ρ K ^ N : ℕ) * (2 * q) ^ (N * I.card) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hgood) (by positivity)
    _ = _ := by
        conv_rhs => rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, ← Nat.cast_prod]

end SigmaModel.CalManyBound

namespace SigmaModel

open Compact Hist CalManyBound

/-- The simultaneous bound of `CalFailureMany`, P2:L4780–4793. -/
theorem CalManyBound.proof_of (count : CalFailureCount.Stmt) : CalManyBound.Stmt := by
  intro n hn C P c₀ cPath hC hc₀ hcP
  obtain ⟨c, b₁, hc, hb₁, count⟩ := count n hn C P c₀ cPath hC hc₀ hcP
  obtain ⟨b₂, hb₂, large⟩ := large_strength hC hc P
  refine ⟨64, c / 512, max b₁ b₂, by norm_num, by positivity, hb₁.trans (le_max_left _ _),
    fun diam => ?_⟩
  refine ⟨⌈512 * Real.log (((2 * diam + 1) ^ 2 : ℕ) : ℝ) / c⌉₊ + 1, Nat.le_add_left _ _,
    fun R hR _ X Y J _ _ _ _ _ _ d hb hr hsm ho G hG hs radius hrad hlog m A hA hdis => ?_⟩
  intro S event
  refine ⟨fun a => measurableSet_differ hr hG Finset.univ S (A a), fun a => ?_, fun I => ?_⟩
  all_goals
    have hb1 : b₁ ≤ d.b := (le_max_left _ _).trans hb
    obtain ⟨hρb, hΔ⟩ := large d.b ((le_max_right _ _).trans hb)
    have hL : 1 ≤ logarithmic C P d.b :=
      one_le_mul_of_one_le_of_one_le hC
        (one_le_pow₀ (by linarith [Real.log_nonneg hr.positive.2.1]))
    have hshape := shape_of hr
    set ρ := ⌈logarithmic C P d.b⌉₊ with hρ
    have hρ1 : 1 ≤ ρ := Nat.one_le_ceil_iff.mpr (one_pos.trans_le hL)
    have h32 : 32 * ρ ≤ radius := by
      have h1 : (ρ : ℝ) < logarithmic C P d.b + 1 := Nat.ceil_lt_add_one (zero_le_one.trans hL)
      have h2 : ((32 * ρ : ℕ) : ℝ) ≤ radius := by
        push_cast
        linarith
      exact_mod_cast h2
  · have h12 : 12 * ρ ≤ radius := (Nat.mul_le_mul_right _ (by omega)).trans h32
    filter_upwards [ae_witness hr hG hs S (Cal.selectNear d (A a) radius) (A a),
      ae_failed_subset hr hG S, ae_failed_subset hr hG (Cal.selectNear d (A a) radius)]
      with z hz h1 h2
    by_contra hne
    exact no_witness hdis hshape h12 a
      (Finset.union_subset h1 (h2.trans fun j hj =>
        Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hj⟩)) (hz hne)
  · set N := radius / (32 * ρ) with hNdef
    have h32pos : 0 < 32 * ρ := by omega
    have hN : 1 ≤ N := (Nat.one_le_div_iff h32pos).mpr h32
    have hNle : 32 * ρ * N ≤ radius := Nat.mul_div_le _ _
    have h16 : 16 * ρ * N ≤ radius :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))).trans hNle
    have hN64 : radius ≤ 64 * ρ * N := by
      have h1 : radius < 32 * ρ * (N + 1) := Nat.lt_mul_div_succ _ h32pos
      have h2 : 32 * ρ * 1 ≤ 32 * ρ * N := Nat.mul_le_mul_left _ hN
      have e1 : 32 * ρ * (N + 1) = 32 * ρ * N + 32 * ρ * 1 := by ring
      have e2 : 64 * ρ * N = 32 * ρ * N + 32 * ρ * N := by ring
      omega
    have hK : (((2 * diam + 1) ^ 2 : ℕ) : ℝ) ≤ Real.exp (c / 512 * radius) := by
      have hpos : (0 : ℝ) < (((2 * diam + 1) ^ 2 : ℕ) : ℝ) := by positivity
      rw [← Real.log_le_iff_le_exp hpos]
      have h1 : 512 * Real.log (((2 * diam + 1) ^ 2 : ℕ) : ℝ) / c ≤ radius :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
      rw [div_le_iff₀ hc] at h1
      linarith
    have hcount : ∀ T I : Finset J, I ⊆ T →
        (d.restrictedRunLaw T ∅).real {w | I ⊆ w.2.1.failures} ≤
          Real.exp (-(c * d.b) * I.card) := by
      intro T I hIT
      have h := (count R hR X Y J d hb1 hr hsm ho T I hIT).2.2
      rwa [neg_mul] at h
    have hκ : 0 ≤ c * d.b := mul_nonneg hc.le (zero_le_one.trans hr.positive.2.1)
    refine (union_bound hr hG hs hκ hcount hshape hN h16 A hdis I).trans ?_
    have he : Real.exp (-(c / 512) * radius * I.card) =
        ∏ _a ∈ I, Real.exp (-(c / 512) * radius) := by
      rw [Finset.prod_const, ← Real.exp_nat_mul]
      congr 1
      ring
    rw [he]
    refine Finset.prod_le_prod₀ (fun a _ => by positivity) fun a _ => ?_
    exact window_bound hc (card_window (hA a).1 (hA a).2) hρb hΔ hN64 hK

end SigmaModel
