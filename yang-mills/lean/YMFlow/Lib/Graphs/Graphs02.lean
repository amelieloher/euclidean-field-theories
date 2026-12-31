module

public import YMFlow.Paper.Defs.AppBLat
public import YMFlow.Lib.Graphs.Graphs01

/-!
# YMFlow.Lib.Graphs.Graphs02

Library subject `Graphs`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Compositions.Count`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Graphs

open YMFlow

/-- The sum over `ℤ`, uniformly in the centre. -/
theorem count1 {a r : ℝ} (ha : 0 < a) (hr : 0 < r) : ∃ K : ℝ, ∀ t : ℝ,
    Summable (fun k : ℤ => Real.exp (-(a * |t - r * k|))) ∧ ∑' k : ℤ, Real.exp (-(a * |t - r * k|)) ≤ K := by
  have hg := YMFlow.Lib.Graphs.summable_B1 (mul_pos ha hr)
  refine ⟨Real.exp (a * r) * ∑' k : ℤ, Real.exp (-(a * r * |(k : ℝ)|)), fun t => ?_⟩
  set k0 : ℤ := ⌊t / r⌋
  have h1 : r * k0 ≤ t := by
    have := Int.floor_le (t / r)
    rw [le_div_iff₀ hr] at this
    linarith
  have h2 : t < r * k0 + r := by
    have := Int.lt_floor_add_one (t / r)
    rw [div_lt_iff₀ hr] at this
    linarith
  have hb : ∀ k : ℤ, Real.exp (-(a * |t - r * k|)) ≤
      Real.exp (a * r) * Real.exp (-(a * r * |((k - k0 : ℤ) : ℝ)|)) := by
    intro k
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h3 : r * |((k - k0 : ℤ) : ℝ)| ≤ |t - r * k| + r := by
      have e : ((k - k0 : ℤ) : ℝ) = (k : ℝ) - k0 := by push_cast; ring
      rw [e]
      have : |r * ((k : ℝ) - k0)| ≤ |t - r * k| + |t - r * k0| := by
        have e2 : r * ((k : ℝ) - k0) = (t - r * k0) - (t - r * k) := by ring
        rw [e2]
        exact (abs_sub _ _).trans (by rw [add_comm])
      rw [abs_mul, abs_of_pos hr] at this
      have : |t - r * k0| ≤ r := by rw [abs_le]; constructor <;> linarith
      linarith
    nlinarith
  have hs : Summable fun k : ℤ => Real.exp (a * r) * Real.exp (-(a * r * |((k - k0 : ℤ) : ℝ)|)) :=
    (hg.comp_injective (sub_left_injective (b := k0))).mul_left _
  refine ⟨Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) hb hs, ?_⟩
  calc ∑' k : ℤ, Real.exp (-(a * |t - r * k|))
      ≤ ∑' k : ℤ, Real.exp (a * r) * Real.exp (-(a * r * |((k - k0 : ℤ) : ℝ)|)) :=
        Summable.tsum_le_tsum hb (Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) hb hs) hs
    _ = Real.exp (a * r) * ∑' k : ℤ, Real.exp (-(a * r * |(k : ℝ)|)) := by
        rw [tsum_mul_left]
        congr 1
        exact (Equiv.subRight k0).tsum_eq (fun k : ℤ => Real.exp (-(a * r * |(k : ℝ)|)))

/-- The sum over `ℤ⁴`, uniformly in the centre. -/
theorem count4 {c r : ℝ} (hc : 0 < c) (hr : 0 < r) : ∃ K : ℝ, ∀ x : Dir → ℝ,
    Summable (fun n : Pt ℤ => Real.exp (-(c * ‖x - r • ptR n‖))) ∧
      ∑' n : Pt ℤ, Real.exp (-(c * ‖x - r • ptR n‖)) ≤ K := by
  obtain ⟨K1, hK1⟩ := count1 (a := c / 4) (by linarith) hr
  refine ⟨K1 ^ 4, fun x => ?_⟩
  set h : Dir → ℤ → ℝ := fun i k => Real.exp (-(c / 4 * |x i - r * k|))
  set P : Pt ℤ → ℝ := fun n => ∏ i, h i (n i)
  have hP0 : 0 ≤ P := fun n => Finset.prod_nonneg fun i _ => Real.exp_nonneg _
  have hle : ∀ n : Pt ℤ, Real.exp (-(c * ‖x - r • ptR n‖)) ≤ P n := by
    intro n
    simp only [P, h]
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hi : ∀ i : Dir, |x i - r * n i| ≤ ‖x - r • ptR n‖ := by
      intro i
      have := norm_le_pi_norm (x - r • ptR n) i
      simpa [ptR, Real.norm_eq_abs] using this
    have : ∑ i : Dir, c / 4 * |x i - r * n i| ≤ c * ‖x - r • ptR n‖ := by
      calc ∑ i : Dir, c / 4 * |x i - r * n i| ≤ ∑ _i : Dir, c / 4 * ‖x - r • ptR n‖ :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (by linarith)
        _ = c * ‖x - r • ptR n‖ := by simp; ring
    simp only [Finset.sum_neg_distrib]
    linarith
  have hK1n : 0 ≤ K1 := le_trans (tsum_nonneg fun _ => Real.exp_nonneg _) (hK1 (x 0)).2
  have hpart : ∀ s : Finset (Pt ℤ), ∑ n ∈ s, P n ≤ K1 ^ 4 := by
    intro s
    set T : (i : Dir) → Finset ℤ := fun i => s.image fun n => n i
    have hsub : s ⊆ Fintype.piFinset T := by
      intro n hn
      rw [Fintype.mem_piFinset]
      intro i
      exact Finset.mem_image_of_mem _ hn
    calc ∑ n ∈ s, P n ≤ ∑ n ∈ Fintype.piFinset T, P n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => hP0 n
      _ = ∏ i, ∑ k ∈ T i, h i k := (Finset.prod_univ_sum T h).symm
      _ ≤ ∏ _i : Dir, K1 := by
          apply Finset.prod_le_prod
          · intro i _
            exact Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
          · intro i _
            exact le_trans (Summable.sum_le_tsum _ (fun _ _ => Real.exp_nonneg _) (hK1 (x i)).1) (hK1 (x i)).2
      _ = K1 ^ 4 := by simp
  have hPs : Summable P := summable_of_sum_le hP0 hpart
  have hs := Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) hle hPs
  exact ⟨hs, (Summable.tsum_le_tsum hle hs hPs).trans (Summable.tsum_le_of_sum_le hPs hpart)⟩

/-- Counting for an injective image in `ℤ⁴` scaled by `r`. -/
theorem count_of_inj {S : Type} (pos : S → Dir → ℝ) (ι : S → Pt ℤ) (hι : Function.Injective ι) {r : ℝ}
    (hr : 0 < r) (hpos : ∀ s, pos s = r • ptR (ι s)) {c : ℝ} (hc : 0 < c) : ∃ K : ℝ, ∀ x : Dir → ℝ,
    Summable (fun s => Real.exp (-(c * ‖x - pos s‖))) ∧ ∑' s, Real.exp (-(c * ‖x - pos s‖)) ≤ K := by
  obtain ⟨K, hK⟩ := count4 hc hr
  refine ⟨K, fun x => ?_⟩
  have h1 := (hK x).1.comp_injective hι
  have e : (fun s => Real.exp (-(c * ‖x - pos s‖))) = (fun n : Pt ℤ => Real.exp (-(c * ‖x - r • ptR n‖))) ∘ ι := by
    funext s
    simp [hpos]
  rw [e]
  refine ⟨h1, le_trans ?_ (hK x).2⟩
  exact Summable.tsum_le_tsum_of_inj ι hι (fun _ _ => Real.exp_nonneg _) (fun _ => le_rfl) h1 (hK x).1

/-- The injection of the links into `ℤ⁴`: `2x + e_i` (twice the midpoint). -/
def linkInj (e : Link ℤ) : Pt ℤ := fun k => 2 * e.1 k + if e.2 = k then 1 else 0

theorem linkInj_injective : Function.Injective linkInj := by
  intro e e' h
  have hc : ∀ k, 2 * e.1 k + (if e.2 = k then 1 else 0) = 2 * e'.1 k + (if e'.2 = k then 1 else 0) :=
    fun k => congrFun h k
  have hd : e.2 = e'.2 := by
    have := hc e.2
    by_contra hne
    rw [if_pos rfl, if_neg (Ne.symm hne)] at this
    omega
  have hp : e.1 = e'.1 := by
    funext k
    have := hc k
    rw [hd] at this
    omega
  exact Prod.ext hp hd

theorem midpt_eq (e : Link ℤ) : midpt e = (1 / 2 : ℝ) • ptR (linkInj e) := by
  funext k
  simp only [midpt, ptR, linkInj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases h : k = e.2
  · subst h
    simp only [if_true]
    push_cast
    ring
  · simp only [h, if_false, Ne.symm h]
    push_cast
    ring

theorem count_sum {α β : Type} (pos : α ⊕ β → Dir → ℝ) {c : ℝ}
    (h1 : ∃ K : ℝ, ∀ x : Dir → ℝ, Summable (fun s => Real.exp (-(c * ‖x - pos (Sum.inl s)‖))) ∧
      ∑' s, Real.exp (-(c * ‖x - pos (Sum.inl s)‖)) ≤ K)
    (h2 : ∃ K : ℝ, ∀ x : Dir → ℝ, Summable (fun s => Real.exp (-(c * ‖x - pos (Sum.inr s)‖))) ∧
      ∑' s, Real.exp (-(c * ‖x - pos (Sum.inr s)‖)) ≤ K) : ∃ K : ℝ, ∀ x : Dir → ℝ,
    Summable (fun s => Real.exp (-(c * ‖x - pos s‖))) ∧ ∑' s, Real.exp (-(c * ‖x - pos s‖)) ≤ K := by
  obtain ⟨K1, h1⟩ := h1
  obtain ⟨K2, h2⟩ := h2
  refine ⟨K1 + K2, fun x => ?_⟩
  have s1 := (h1 x).1
  have s2 := (h2 x).1
  have hs := HasSum.sum (f := fun s => Real.exp (-(c * ‖x - pos s‖))) s1.hasSum s2.hasSum
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq]
  exact add_le_add (h1 x).2 (h2 x).2

end YMFlow.Lib.Graphs
