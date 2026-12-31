module

public import SigmaModel.Statements.Loc.Differences
import SigmaModel.Proofs.Bg.Polymer.Count.Tour
import SigmaModel.Proofs.Obs.Loads.Distance
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Sum

/-!
# LocSparseProbability (L2990–L2996)

A site tour is sampled at intervals of a fixed length. Balls around the sampled
sites cover the tour, and each successive centre has only polynomially many
choices. A weighted binomial bound absorbs the entropy of choosing marked bonds.
-/

public section

open MeasureTheory SimpleGraph
open scoped Classical

namespace SigmaModel
namespace LocSparseProbability

variable {G : Type} [AddCommGroup G] (T : Periods G)

private def siteGraph : SimpleGraph G where
  Adj x y := x ≠ y ∧ T.Adj x y
  symm := ⟨fun _ _ ⟨hne, i, hi⟩ => ⟨hne.symm, i, hi.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem induce_connected {E : Finset G} {x : G} (hx : x ∈ E)
    (hE : T.Connected E) : ((siteGraph T).induce (E : Set G)).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨x, hx⟩, ?_⟩
  rintro ⟨y, hy⟩
  have h := hE x hx y hy
  revert hy
  induction h with
  | refl => intro; exact Reachable.refl _
  | @tail a z _ haz ih =>
    intro hz
    have ha : a ∈ E := by
      rename_i hxa
      cases hxa with
      | refl => exact hx
      | tail _ ha => exact ha.1
    apply (ih ha).trans
    by_cases he : a = z
    · subst z
      exact Reachable.refl _
    · exact Adj.reachable (G := (siteGraph T).induce (E : Set G)) ⟨he, haz.2⟩

private theorem graphDist_le_one {x y : G} (h : T.Adj x y) :
    T.graphDist x y ≤ 1 := by
  have forward (a : G) (i : Fin 2) : T.graphDist a (a + T.step i) ≤ 1 := by
    rw [← ObsLoads.stepNorm_unit i]
    exact ObsLoads.graphDist_le T (z := unitStep i) (by simp [Periods.step])
  obtain ⟨i, rfl | rfl⟩ := h
  · exact forward _ _
  · rw [ObsLoads.graphDist_symm]
    exact forward _ _

variable [Fintype G]

private noncomputable def ball (m : ℕ) (x : G) : Finset G :=
  Finset.univ.filter fun y => T.graphDist x y ≤ m

private theorem card_ball (m : ℕ) (x : G) : (ball T m x).card ≤ (2 * m + 1) ^ 2 := by
  let J := Finset.Icc (-(m : ℤ)) m
  let f (a : ℤ × ℤ) := x + T.proj ![a.1, a.2]
  have hsub : ball T m x ⊆ (J ×ˢ J).image f := by
    intro y hy
    have hdist := (Finset.mem_filter.mp hy).2
    obtain ⟨z, hz, hnorm⟩ := ObsLoads.graphDist_witness T x y
    have hsize : (z 0).natAbs + (z 1).natAbs ≤ m := hnorm.trans_le hdist
    refine Finset.mem_image.mpr ⟨(z 0, z 1), ?_, ?_⟩
    · simp only [J, Finset.mem_product, Finset.mem_Icc]
      omega
    · have hvec : (![z 0, z 1] : Lattice) = z := by
        funext i
        fin_cases i <;> rfl
      simp [f, hvec, hz]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product]
  have hJ : J.card = 2 * m + 1 := by
    dsimp [J]
    rw [Int.card_Icc]
    omega
  rw [hJ, sq]

private noncomputable def coverFamily (m : ℕ) : ℕ → G → Finset (Finset G)
  | 0, x => {ball T m x}
  | j + 1, x => (ball T m x).biUnion fun y =>
    (coverFamily m j y).image (fun D => ball T m x ∪ D)

private theorem card_coverFamily (m j : ℕ) (x : G) :
    (coverFamily T m j x).card ≤ ((2 * m + 1) ^ 2) ^ j := by
  induction j generalizing x with
  | zero => simp [coverFamily]
  | succ j ih =>
    rw [coverFamily, pow_succ']
    exact (Finset.card_biUnion_le_card_mul _ _ _ fun y _ =>
      Finset.card_image_le.trans (ih y)).trans
      (Nat.mul_le_mul_right _ (card_ball T m x))

private theorem card_cover (m j : ℕ) {x : G} {D : Finset G}
    (hD : D ∈ coverFamily T m j x) : D.card ≤ (j + 1) * (2 * m + 1) ^ 2 := by
  induction j generalizing x D with
  | zero =>
    have h : D = ball T m x := by simpa [coverFamily] using hD
    simpa [h] using card_ball T m x
  | succ j ih =>
    rw [coverFamily] at hD
    obtain ⟨y, _, hy⟩ := Finset.mem_biUnion.mp hD
    obtain ⟨D', hD', rfl⟩ := Finset.mem_image.mp hy
    rw [Nat.succ_mul, add_comm]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (card_ball T m x) (ih hD'))

private theorem walk_in_ball {x y : G} (p : (siteGraph T).Walk x y) {i m : ℕ}
    (hi : i ≤ m) : p.getVert i ∈ ball T m x := by
  have hstep (k : ℕ) : T.graphDist (p.getVert k) (p.getVert (k + 1)) ≤ 1 := by
    by_cases hk : k < p.length
    · exact graphDist_le_one T (p.adj_getVert_succ hk).2
    · rw [p.getVert_of_length_le (by omega : p.length ≤ k),
        p.getVert_of_length_le (by omega : p.length ≤ k + 1),
        ObsLoads.graphDist_self]
      omega
  have h := ObsLoads.graphDist_along T hstep 0 i
  rw [p.getVert_zero, zero_add, one_mul] at h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.trans hi⟩

private theorem walk_cover (m j : ℕ) (hm : 0 < m) {x y : G}
    (p : (siteGraph T).Walk x y) (hp : p.length < (j + 1) * m) :
    ∃ D ∈ coverFamily T m j x, p.support.toFinset ⊆ D := by
  induction j generalizing x y with
  | zero =>
    refine ⟨ball T m x, by simp [coverFamily], ?_⟩
    intro z hz
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hz)
    exact walk_in_ball T p (hi.trans (by simpa using hp.le))
  | succ j ih =>
    have hlen : (p.drop m).length < (j + 1) * m := by
      rw [Walk.drop_length]
      rw [Nat.succ_mul] at hp
      have : 0 < (j + 1) * m := Nat.mul_pos (by omega) hm
      omega
    obtain ⟨D, hD, hcover⟩ := ih (p.drop m) hlen
    refine ⟨ball T m x ∪ D, ?_, ?_⟩
    · rw [coverFamily]
      exact Finset.mem_biUnion.mpr ⟨p.getVert m, walk_in_ball T p le_rfl,
        Finset.mem_image.mpr ⟨D, hD, rfl⟩⟩
    · intro z hz
      obtain ⟨i, rfl, _⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hz)
      apply Finset.mem_union.mpr
      by_cases hi : i ≤ m
      · exact Or.inl (walk_in_ball T p hi)
      · right
        apply hcover
        rw [List.mem_toFinset, ← Nat.add_sub_of_le (by omega : m ≤ i), ← Walk.drop_getVert]
        exact Walk.getVert_mem_support _ _

private noncomputable def touchingBonds (D : Finset G) : Finset (EdgeOf G) :=
  let oriented := D ×ˢ (Finset.univ : Finset (Fin 2))
  oriented ∪ oriented.image (fun e => (e.1 - T.step e.2, e.2))

omit [Fintype G] in
private theorem mem_touchingBonds {D : Finset G} {e : EdgeOf G}
    (he : e.1 ∈ D ∨ T.tip e ∈ D) : e ∈ touchingBonds T D := by
  rcases he with h | h
  · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)
  · apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(T.tip e, e.2),
      Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩, by simp [Periods.tip]⟩

omit [Fintype G] in
private theorem card_touchingBonds (D : Finset G) :
    (touchingBonds T D).card ≤ 4 * D.card := by
  unfold touchingBonds
  dsimp only
  refine (Finset.card_union_le _ _).trans (le_trans
    (Nat.add_le_add_left Finset.card_image_le _) ?_)
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  omega

private theorem choose_mul_exp_le {B A : ℝ} (hB : 0 < B) {N j : ℕ}
    (hN : (N : ℝ) ≤ 4 * (j + 1) * B) :
    (N.choose j : ℝ) * Real.exp (-A * j) ≤
      Real.exp (4 * (j + 1) + (Real.log B - A) * j) := by
  have hterm : (B⁻¹) ^ j * (N.choose j : ℝ) ≤ (B⁻¹ + 1) ^ N := by
    by_cases hj : j ≤ N
    · rw [add_pow]
      simpa only [one_pow, mul_one] using
        (Finset.single_le_sum (f := fun i => B⁻¹ ^ i * (1 : ℝ) ^ (N - i) * N.choose i)
          (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj)]
      simp only [Nat.cast_zero, mul_zero]
      positivity
  have hinv : (N : ℝ) * B⁻¹ ≤ 4 * (j + 1) := by
    rw [← div_eq_mul_inv, div_le_iff₀ hB]
    exact hN
  have hpow : (B⁻¹ + 1) ^ N ≤ Real.exp (4 * (j + 1)) := by
    rw [← Real.exp_le_exp] at hinv
    rw [Real.exp_nat_mul] at hinv
    exact (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _).trans hinv
  have hBpow : B ^ j = Real.exp (Real.log B * j) := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log hB]
  have hcancel : (B⁻¹) ^ j * B ^ j = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hB.ne', one_pow]
  calc
    _ = ((B⁻¹) ^ j * (N.choose j : ℝ)) * B ^ j * Real.exp (-A * j) := by
      rw [mul_right_comm _ _ (B ^ j), hcancel, one_mul]
    _ ≤ Real.exp (4 * (j + 1)) * B ^ j * Real.exp (-A * j) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hterm.trans hpow)
        (by positivity)) (Real.exp_pos _).le
    _ = _ := by rw [hBpow, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

private theorem mul_cover_count_le {B A : ℝ} (hB : 0 < B)
    (hA : 2 * Real.log B + 5 ≤ A) (j : ℕ) :
    B ^ j * Real.exp (4 * (j + 1) + (Real.log B - A) * j) ≤ Real.exp (4 - j) := by
  have h : B ^ j = Real.exp (j * Real.log B) := by
    rw [Real.exp_nat_mul, Real.exp_log hB]
  rw [h, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_nonneg (sub_nonneg.mpr hA) (Nat.cast_nonneg j)]

private theorem measure_finset_union_le {Ω ι : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Finset ι) (s : ι → Set Ω) {W : ℝ}
    (h : ∀ i ∈ F, μ (s i) ≤ ENNReal.ofReal W) :
    μ (⋃ i ∈ F, s i) ≤ ENNReal.ofReal ((F.card : ℝ) * W) := by
  refine (measure_biUnion_finset_le F s).trans ((Finset.sum_le_sum h).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

private def coverEvent {Ω : Type} (mark : Ω → EdgeOf G → Prop) (m j : ℕ) (x : G) : Set Ω :=
  ⋃ D ∈ coverFamily T m j x, ⋃ I ∈ (touchingBonds T D).powersetCard j, {q | ∀ e ∈ I, mark q e}

private theorem measure_coverEvent_le {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (mark : Ω → EdgeOf G → Prop) (m j : ℕ) (x : G) (A : ℝ)
    (hA : 2 * Real.log ((2 * (m : ℝ) + 1) ^ 2) + 5 ≤ A)
    (hμ : ∀ I : Finset (EdgeOf G), μ {q | ∀ e ∈ I, mark q e} ≤
      ENNReal.ofReal (Real.exp (-A * I.card))) :
    μ (coverEvent T mark m j x) ≤ ENNReal.ofReal (Real.exp (4 - j)) := by
  let B : ℝ := (2 * (m : ℝ) + 1) ^ 2
  have hB : 0 < B := by dsimp [B]; positivity
  have hbound (D : Finset G) (hD : D ∈ coverFamily T m j x) :
      μ (⋃ I ∈ (touchingBonds T D).powersetCard j, {q | ∀ e ∈ I, mark q e}) ≤
        ENNReal.ofReal (Real.exp (4 * (j + 1) + (Real.log B - A) * j)) := by
    refine (measure_finset_union_le μ _ _ (W := Real.exp (-A * j)) (fun I hI => ?_)).trans ?_
    · simpa only [(Finset.mem_powersetCard.mp hI).2] using hμ I
    · rw [Finset.card_powersetCard]
      have hN := (card_touchingBonds T D).trans
        (Nat.mul_le_mul_left 4 (card_cover T m j hD))
      exact ENNReal.ofReal_le_ofReal (choose_mul_exp_le hB (by
        dsimp [B]
        exact_mod_cast (by simpa only [Nat.mul_assoc] using hN :
          (touchingBonds T D).card ≤ 4 * (j + 1) * (2 * m + 1) ^ 2)))
  refine (measure_finset_union_le μ _ _ hbound).trans (ENNReal.ofReal_le_ofReal ?_)
  have hcount : ((coverFamily T m j x).card : ℝ) ≤ B ^ j := by
    dsimp [B]
    exact_mod_cast card_coverFamily T m j x
  exact (mul_le_mul_of_nonneg_right hcount (Real.exp_pos _).le).trans
    (mul_cover_count_le hB hA j)

private theorem sparse_failure_witness {b P : ℝ} (hb : 0 ≤ b) {l m : ℕ}
    (hl : 2 ≤ l) (hm : 0 < m) (hrate : 2 ≤ b ^ (-P) * m)
    {I : Finset (EdgeOf G)} {x : G} (h : ¬ locSparseAt T I b P l x) :
    ∃ j, l / m ≤ j ∧ ∃ D ∈ coverFamily T m j x,
      ∃ J ∈ (touchingBonds T D).powersetCard j, J ⊆ I := by
  unfold locSparseAt at h
  push Not at h
  obtain ⟨E, hc, hx, hsize, hmarks⟩ := h
  obtain ⟨p, hlen, hsupp⟩ :=
    Bg.SupportTour.proof (siteGraph T) E x hx (induce_connected T hx hc)
  have hplen : l ≤ p.length := by omega
  let j := p.length / m
  have hjm : j * m ≤ p.length := Nat.div_mul_le_self _ _
  have hjcard : (j : ℝ) * m ≤ 2 * E.card := by
    exact_mod_cast hjm.trans (show p.length ≤ 2 * E.card by omega)
  have hj : (j : ℝ) ≤ b ^ (-P) * E.card := by
    nlinarith [mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg j),
      mul_le_mul_of_nonneg_left hjcard (Real.rpow_nonneg hb (-P))]
  have hcard : j ≤ (locMarksIn T I E).card := by
    exact_mod_cast hj.trans hmarks.le
  obtain ⟨J, hJE, hJ⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨D, hD, hED⟩ := walk_cover T m j hm p
    ((Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self j))
  rw [hsupp] at hED
  refine ⟨j, Nat.div_le_div_right hplen, D, hD, J,
    Finset.mem_powersetCard.mpr ⟨?_, hJ⟩, ?_⟩
  · intro e he
    have heE := (Finset.mem_filter.mp (hJE he)).2
    exact mem_touchingBonds T (heE.imp (fun h => hED h) (fun h => hED h))
  · intro e he
    exact (Finset.mem_filter.mp (hJE he)).1

private theorem cover_scale {b P : ℝ} (hb : 2 ≤ b) (hP : 1 ≤ P) :
    let m := ⌈b ^ (P + 1)⌉₊
    0 < m ∧ (m : ℝ) ≤ 2 * b ^ (P + 1) ∧ 2 ≤ b ^ (-P) * m := by
  let r := b ^ (P + 1)
  have hb1 : 1 ≤ b := by linarith
  have hr : 1 ≤ r := Real.one_le_rpow hb1 (by linarith)
  have hr0 : 0 < r := by linarith
  have hceil := Nat.ceil_lt_add_one hr0.le
  have hprod : b ^ (-P) * r = b := by
    dsimp [r]
    rw [← Real.rpow_add (by linarith : 0 < b),
      show -P + (P + 1) = 1 by ring, Real.rpow_one]
  refine ⟨Nat.ceil_pos.mpr hr0, by linarith, ?_⟩
  calc
    2 ≤ b := hb
    _ = b ^ (-P) * r := hprod.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil r) (Real.rpow_nonneg (by linarith) (-P))

private theorem cutoff_absorbs_entropy {b P Pcut c : ℝ} {m : ℕ} (hb : 2 ≤ b)
    (hP : 1 ≤ P) (hcut : 1000 ≤ Pcut) (hc : 0 < c)
    (hs : 1 ≤ Real.log b) (hs' : (25 + 4 * (P + 1)) / c ≤ Real.log b)
    (hm : (m : ℝ) ≤ 2 * b ^ (P + 1)) :
    2 * Real.log ((2 * (m : ℝ) + 1) ^ 2) + 5 ≤ c * Real.log b ^ (2 * Pcut) := by
  have hb0 : 0 < b := by linarith
  have hr : 1 ≤ b ^ (P + 1) := Real.one_le_rpow (by linarith) (by linarith)
  have hlog : Real.log (2 * (m : ℝ) + 1) ≤ 5 + (P + 1) * Real.log b := by
    calc
      _ ≤ Real.log (5 * b ^ (P + 1)) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 5 + (P + 1) * Real.log b := by
        rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hb0 _).ne',
          Real.log_rpow hb0]
      _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (x := 5) (by norm_num)]
  have hsc := (div_le_iff₀ hc).mp hs'
  have hpow := Real.rpow_le_rpow_of_exponent_le hs (show (2 : ℝ) ≤ 2 * Pcut by linarith)
  rw [Real.rpow_two] at hpow
  calc
    _ ≤ 25 + 4 * (P + 1) * Real.log b := by rw [Real.log_pow]; norm_num; linarith
    _ ≤ (25 + 4 * (P + 1)) * Real.log b := by linarith
    _ ≤ c * Real.log b ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hsc (by linarith : 0 ≤ Real.log b)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow hc.le

private theorem geometric_tail (l m : ℕ) {r : ℝ} (hr : 0 < r)
    (hm : 0 < m) (hmr : (m : ℝ) ≤ 2 * r) :
    (∑' k : ℕ, ENNReal.ofReal (Real.exp (4 - ((l / m + k : ℕ) : ℝ)))) ≤
      ENNReal.ofReal ((Real.exp 5 / (1 - Real.exp (-1))) *
        Real.exp (-(1 / 2 : ℝ) * l / r)) := by
  let J := l / m
  let ρ := Real.exp (-1)
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have heq (k : ℕ) : Real.exp (4 - ((J + k : ℕ) : ℝ)) = Real.exp (4 - J) * ρ ^ k := by
    rw [Nat.cast_add, show ρ ^ k = Real.exp ((k : ℝ) * (-1)) from
      (Real.exp_nat_mul _ _).symm, ← Real.exp_add]
    congr 1
    ring
  change (∑' k : ℕ, ENNReal.ofReal (Real.exp (4 - ((J + k : ℕ) : ℝ)))) ≤ _
  simp_rw [heq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
    ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left (Real.exp (4 - J))),
    tsum_mul_left, tsum_geometric_of_lt_one hρ0.le hρ1]
  apply ENNReal.ofReal_le_ofReal
  have hdiv : l < (J + 1) * m := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self J)
  have hcast : (l : ℝ) ≤ ((J : ℝ) + 1) * m := by exact_mod_cast hdiv.le
  have hquot : (l : ℝ) / r ≤ 2 * ((J : ℝ) + 1) := by
    apply (div_le_iff₀ hr).mpr
    nlinarith [mul_le_mul_of_nonneg_left hmr (by positivity : 0 ≤ (J : ℝ) + 1)]
  have hexp : 4 - (J : ℝ) ≤ 5 + (-(1 / 2 : ℝ) * l / r) := by
    rw [mul_div_assoc]
    linarith
  calc
    _ ≤ Real.exp (5 + (-(1 / 2 : ℝ) * l / r)) * (1 - ρ)⁻¹ :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp) (inv_nonneg.mpr (sub_nonneg.mpr hρ1.le))
    _ = _ := by rw [Real.exp_add, div_eq_mul_inv]; ring

private theorem measure_nonsparse_le {n : ℕ} {b P ε u A : ℝ} {m l : ℕ}
    (μ : Measure (Config G n)) (x : G) (hb : 0 ≤ b) (hl : 2 ≤ l)
    (hm : 0 < m) (hmr : (m : ℝ) ≤ 2 * b ^ (P + 1)) (hrate : 2 ≤ b ^ (-P) * m)
    (hr : 0 < b ^ (P + 1)) (hA : 2 * Real.log ((2 * (m : ℝ) + 1) ^ 2) + 5 ≤ A)
    (hμ : ∀ I : Finset (EdgeOf G), μ {q | ∀ e ∈ I, ε * u / 2 < ‖T.diff q e‖} ≤
      ENNReal.ofReal (Real.exp (-A * I.card))) :
    μ {q | ¬ locSparseAt T (locMarks T q ε u) b P l x} ≤
      ENNReal.ofReal ((Real.exp 5 / (1 - Real.exp (-1))) *
        Real.exp (-(1 / 2 : ℝ) * l / b ^ (P + 1))) := by
  let mark (q : Config G n) (e : EdgeOf G) := ε * u / 2 < ‖T.diff q e‖
  let events (k : ℕ) := coverEvent T mark m (l / m + k) x
  have hsub : {q | ¬ locSparseAt T (locMarks T q ε u) b P l x} ⊆ ⋃ k, events k := by
    intro q hq
    obtain ⟨j, hj, D, hD, I, hI, hmarks⟩ := sparse_failure_witness T hb hl hm hrate hq
    refine Set.mem_iUnion.mpr ⟨j - l / m, ?_⟩
    dsimp only [events]
    rw [Nat.add_sub_of_le hj]
    exact Set.mem_biUnion hD (Set.mem_biUnion hI fun e he =>
      (Finset.mem_filter.mp (hmarks he)).2)
  calc
    _ ≤ μ (⋃ k, events k) := measure_mono hsub
    _ ≤ ∑' k, μ (events k) := measure_iUnion_le events
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (Real.exp (4 - ((l / m + k : ℕ) : ℝ))) :=
      ENNReal.tsum_le_tsum fun k => measure_coverEvent_le T μ mark m (l / m + k) x A hA hμ
    _ ≤ _ := geometric_tail l m hr hm hmr

end LocSparseProbability

open LocSparseProbability in
theorem LocSparseProbability.proof : LocSparseProbability.Stmt := by
  intro n _ P Pcut c hP hcut hc
  let s₀ : ℝ := max 2 ((25 + 4 * (P + 1)) / c)
  have hs₀ : 2 ≤ s₀ := le_max_left _ _
  have hsize₀ : 2 ≤ Real.exp s₀ := (by linarith : 2 ≤ s₀ + 1).trans
    (Real.add_one_le_exp s₀)
  have hconst : 0 < Real.exp 5 / (1 - Real.exp (-1)) :=
    div_pos (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
  refine ⟨1 / 2, Real.exp 5 / (1 - Real.exp (-1)), Real.exp s₀,
    by norm_num, hconst, by linarith, ?_⟩
  intro b u ε hb _ _ t w l _ _ _ _ _ hl
  dsimp only
  intro μ _ hμ x
  have hb2 : 2 ≤ b := hsize₀.trans hb
  have hbpos : 0 < b := by linarith
  have hs := (Real.le_log_iff_exp_le hbpos).mpr hb
  have hs' : (25 + 4 * (P + 1)) / c ≤ Real.log b := (le_max_right _ _).trans hs
  have hl' : 2 ≤ l := by
    have hpow : b ^ (2 : ℝ) ≤ b ^ (P + 3) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_two] at hpow
    have : (2 : ℝ) ≤ (l : ℝ) := by nlinarith [sq_nonneg (b - 2)]
    exact_mod_cast this
  let m := ⌈b ^ (P + 1)⌉₊
  obtain ⟨hm, hmr, hrate⟩ := cover_scale hb2 hP
  let A := c * Real.log b ^ (2 * Pcut)
  have hA : 2 * Real.log ((2 * (m : ℝ) + 1) ^ 2) + 5 ≤ A :=
    cutoff_absorbs_entropy hb2 hP hcut hc (by linarith) hs' hmr
  apply measure_nonsparse_le (Periods.square t w) μ x hbpos.le hl' hm hmr hrate
    (Real.rpow_pos_of_pos hbpos _) hA
  intro I
  rw [show -A * (I.card : ℝ) = -c * I.card * Real.log b ^ (2 * Pcut) by dsimp [A]; ring]
  exact hμ I

end SigmaModel
