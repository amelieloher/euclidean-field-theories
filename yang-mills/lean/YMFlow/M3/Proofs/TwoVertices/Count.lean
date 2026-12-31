module

public import YMFlow.M3.Proofs.TwoVertices.Sites
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.SpecialFunctions.Exponential
import YMFlow.Lib.Graphs.Graphs02
import YMFlow.Lib.Misc.Misc06
import YMFlow.Lib.Poly.Poly03

/-!
# l.twovertices, helper: counting

`Σ_s exp(-a|x - pos s|)` over the joint sites is bounded uniformly in `x` (copied from Compositions/Count.lean);
products over the slots give the sums over configurations (`summable_pi_prod`); the polynomial factors are absorbed
by half of the exponential (`poly_exp_le`); the lattice points in a ball are at most `(2ρ+1)⁴` (`box_count`); the
dominating function `domFn` of the sums over two vertices is summable with the sum at most `M(2ρ+1)⁴`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TwoVertices

open YMFlow YMFlow.M3

variable {N : ℕ} {b : ℕ}

/-- **Counting on the joint sites**, Euclidean distances. -/
theorem count_site (hb : 1 ≤ b) {a : ℝ} (ha : 0 < a) : ∃ K : ℝ, ∀ x : Dir → ℝ,
    Summable (fun s : JSite => Real.exp (-(a * enorm4 ((jointSiteSites b).pos s - x)))) ∧
      ∑' s : JSite, Real.exp (-(a * enorm4 ((jointSiteSites b).pos s - x))) ≤ K := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hfL : ∃ K : ℝ, ∀ x : Dir → ℝ, Summable (fun s => Real.exp (-(a * ‖x - (fineLinkSites b).pos s‖))) ∧
      ∑' s, Real.exp (-(a * ‖x - (fineLinkSites b).pos s‖)) ≤ K :=
    Lib.Graphs.count_of_inj _ Lib.Graphs.linkInj Lib.Graphs.linkInj_injective (r := (b : ℝ)⁻¹ * (1 / 2)) (by positivity)
      (fun e => by
        change (b : ℝ)⁻¹ • midpt e = _
        rw [Lib.Graphs.midpt_eq, smul_smul]) ha
  have hcL : ∃ K : ℝ, ∀ x : Dir → ℝ, Summable (fun s => Real.exp (-(a * ‖x - linkSites.pos s‖))) ∧
      ∑' s, Real.exp (-(a * ‖x - linkSites.pos s‖)) ≤ K :=
    Lib.Graphs.count_of_inj _ Lib.Graphs.linkInj Lib.Graphs.linkInj_injective (r := 1 / 2) (by norm_num) (fun e => Lib.Graphs.midpt_eq e) ha
  have hfP : ∃ K : ℝ, ∀ x : Dir → ℝ, Summable (fun s => Real.exp (-(a * ‖x - (finePtSites b).pos s‖))) ∧
      ∑' s, Real.exp (-(a * ‖x - (finePtSites b).pos s‖)) ≤ K :=
    Lib.Graphs.count_of_inj _ id Function.injective_id (r := (b : ℝ)⁻¹) (by positivity) (fun _ => rfl) ha
  obtain ⟨K, hK⟩ := Lib.Graphs.count_sum (jointSiteSites b).pos (Lib.Graphs.count_sum (jointLinkSites b).pos hfL hcL) hfP
  refine ⟨K, fun x => ?_⟩
  have hle : ∀ s : JSite, Real.exp (-(a * enorm4 ((jointSiteSites b).pos s - x))) ≤
      Real.exp (-(a * ‖x - (jointSiteSites b).pos s‖)) := by
    intro s
    apply Real.exp_le_exp.mpr
    have := Lib.Poly.norm_le_enorm4 ((jointSiteSites b).pos s - x)
    rw [norm_sub_rev] at this
    nlinarith
  have hs := Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) hle (hK x).1
  exact ⟨hs, (Summable.tsum_le_tsum hle hs (hK x).1).trans (hK x).2⟩

/-- **Sums of products over the slots.** -/
theorem summable_pi_prod {ι α : Type*} [Fintype ι] [DecidableEq ι] {g : α → ℝ} (hg : ∀ a, 0 ≤ g a) {M : ℝ}
    (hM : ∀ u : Finset α, ∑ a ∈ u, g a ≤ M) :
    Summable (fun c : ι → α => ∏ i, g (c i)) ∧ ∑' c : ι → α, ∏ i, g (c i) ≤ M ^ Fintype.card ι := by
  have hP0 : 0 ≤ fun c : ι → α => ∏ i, g (c i) := fun c => Finset.prod_nonneg fun i _ => hg _
  have hpart : ∀ s : Finset (ι → α), ∑ c ∈ s, ∏ i, g (c i) ≤ M ^ Fintype.card ι := by
    intro s
    classical
    set T : ι → Finset α := fun i => s.image fun c => c i
    have hsub : s ⊆ Fintype.piFinset T := fun c hc =>
      Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hc
    calc ∑ c ∈ s, ∏ i, g (c i) ≤ ∑ c ∈ Fintype.piFinset T, ∏ i, g (c i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => hP0 c
      _ = ∏ i, ∑ a ∈ T i, g a := (Finset.prod_univ_sum T (fun _ a => g a)).symm
      _ ≤ ∏ _i : ι, M :=
          Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun a _ => hg a) fun i _ => hM (T i)
      _ = M ^ Fintype.card ι := by simp
  have hs := summable_of_sum_le hP0 hpart
  exact ⟨hs, hs.tsum_le_of_sum_le hpart⟩

/-- Counting on the slots (a site and a colour). -/
theorem count_slot (hb : 1 ≤ b) {a : ℝ} (ha : 0 < a) : ∃ K : ℝ, ∀ (x : Dir → ℝ) (u : Finset (JSlot N)),
    ∑ p ∈ u, Real.exp (-(a * enorm4 ((jointSiteSites b).pos p.1 - x))) ≤ K := by
  classical
  obtain ⟨K, hK⟩ := count_site hb ha
  refine ⟨Fintype.card (LieIdx N) * K, fun x u => ?_⟩
  set h : JSite → ℝ := fun s => Real.exp (-(a * enorm4 ((jointSiteSites b).pos s - x)))
  have hsub : u ⊆ (u.image Prod.fst) ×ˢ (Finset.univ : Finset (LieIdx N)) := fun p hp =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩
  calc ∑ p ∈ u, h p.1 ≤ ∑ p ∈ (u.image Prod.fst) ×ˢ (Finset.univ : Finset (LieIdx N)), h p.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.exp_nonneg _
    _ = Fintype.card (LieIdx N) * ∑ s ∈ u.image Prod.fst, h s := by
        rw [Finset.sum_product]
        simp [Finset.mul_sum]
    _ ≤ Fintype.card (LieIdx N) * K := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact ((hK x).1.sum_le_tsum _ fun _ _ => Real.exp_nonneg _).trans (hK x).2

/-- **The configurations of cell point `0`.** -/
theorem count_cfg (hb : 1 ≤ b) (k : ℕ) {a : ℝ} (ha : 0 < a) : ∃ M : ℝ,
    Summable (fun c : Cfg0 N b k => Real.exp (-(a * cfgDist b c.1))) ∧
      ∑' c : Cfg0 N b k, Real.exp (-(a * cfgDist b c.1)) ≤ M := by
  have ha' : 0 < a / (k + 1) := by positivity
  obtain ⟨K, hK⟩ := count_slot (N := N) hb ha'
  set g : JSlot N → ℝ := fun p => Real.exp (-(a / (k + 1) * enorm4 ((jointSiteSites b).pos p.1 - 0)))
  obtain ⟨hs, ht⟩ := summable_pi_prod (ι := Fin (k + 1)) (g := g) (fun _ => Real.exp_nonneg _) (hK 0)
  have hle : ∀ c : Cfg0 N b k, Real.exp (-(a * cfgDist b c.1)) ≤ ∏ r, g (c.1 r) := by
    intro c
    simp only [g, ← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have h1 : ∀ r, a / (k + 1) * enorm4 ((jointSiteSites b).pos (c.1 r).1 - 0) ≤ a / (k + 1) * cfgDist b c.1 :=
      fun r => mul_le_mul_of_nonneg_left (by rw [sub_zero]; exact enorm4_pos_le c r) ha'.le
    have h2 := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => h1 r
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : ((k + 1 : ℕ) : ℝ) * (a / (k + 1) * cfgDist b c.1) = a * cfgDist b c.1 := by
      push_cast; field_simp
    simp only [Finset.sum_neg_distrib]
    linarith
  have hsub := hs.subtype {c | sCellPt b (c 0).1 = 0}
  have hs' := Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) hle hsub
  refine ⟨K ^ Fintype.card (Fin (k + 1)), hs', (Summable.tsum_le_tsum hle hs' hsub).trans ?_⟩
  exact (hs.tsum_subtype_le _ _ fun c => Finset.prod_nonneg fun r _ => Real.exp_nonneg _).trans ht

/-- **Polynomial factors are absorbed by half of the exponential.** -/
theorem poly_exp_le (P : ℕ) {a : ℝ} (ha : 0 < a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℝ, 0 ≤ d →
    (1 + d) ^ P * Real.exp (-(a * d)) ≤ C * Real.exp (-(a / 2 * d)) := by
  refine ⟨P.factorial * (2 / a) ^ P * Real.exp (a / 2), by positivity, fun d hd => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (x := a / 2 * (1 + d)) (by positivity) P
  have hf : (0 : ℝ) < P.factorial := by exact_mod_cast P.factorial_pos
  rw [div_le_iff₀ hf, mul_pow] at h1
  have h2 : (1 + d) ^ P ≤ P.factorial * (2 / a) ^ P * Real.exp (a / 2) * Real.exp (a / 2 * d) := by
    have e : Real.exp (a / 2 * (1 + d)) = Real.exp (a / 2) * Real.exp (a / 2 * d) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : (2 / a) ^ P * (a / 2) ^ P = 1 := by
      rw [← mul_pow]; field_simp; simp
    calc (1 + d) ^ P = (2 / a) ^ P * ((a / 2) ^ P * (1 + d) ^ P) := by rw [← mul_assoc, e2, one_mul]
      _ ≤ (2 / a) ^ P * (Real.exp (a / 2 * (1 + d)) * P.factorial) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by rw [e]; ring
  calc (1 + d) ^ P * Real.exp (-(a * d))
      ≤ P.factorial * (2 / a) ^ P * Real.exp (a / 2) * Real.exp (a / 2 * d) * Real.exp (-(a * d)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
    _ = P.factorial * (2 / a) ^ P * Real.exp (a / 2) * Real.exp (-(a / 2 * d)) := by
        rw [mul_assoc _ (Real.exp _), ← Real.exp_add]; ring_nf

/-- **The lattice points in a ball.** -/
theorem box_count {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Summable (fun y : Pt ℤ => if enorm4 (ptR y) ≤ ρ then (1 : ℝ) else 0) ∧
      ∑' y : Pt ℤ, (if enorm4 (ptR y) ≤ ρ then (1 : ℝ) else 0) ≤ (2 * ρ + 1) ^ 4 := by
  set n : ℤ := ⌊ρ⌋
  have hn : 0 ≤ n := Int.floor_nonneg.mpr hρ
  set S : Finset (Pt ℤ) := Fintype.piFinset fun _ => Finset.Icc (-n) n
  have hout : ∀ y ∉ S, (if enorm4 (ptR y) ≤ ρ then (1 : ℝ) else 0) = 0 := by
    intro y hy
    rw [if_neg]
    intro h
    apply hy
    rw [Fintype.mem_piFinset]
    intro i
    have hi := (Lib.Misc.abs_le_enorm4 (ptR y) i).trans h
    simp only [ptR] at hi
    rw [abs_le] at hi
    rw [Finset.mem_Icc]
    constructor
    · have : ((-y i : ℤ) : ℝ) ≤ ρ := by push_cast; linarith
      have := Int.le_floor.mpr this
      omega
    · exact Int.le_floor.mpr hi.2
  refine ⟨summable_of_ne_finset_zero hout, ?_⟩
  rw [tsum_eq_sum hout]
  calc ∑ y ∈ S, (if enorm4 (ptR y) ≤ ρ then (1 : ℝ) else 0) ≤ ∑ _y ∈ S, (1 : ℝ) :=
        Finset.sum_le_sum fun y _ => by split_ifs <;> norm_num
    _ = (S.card : ℝ) := by simp
    _ = ((2 * n + 1 : ℤ) : ℝ) ^ 4 := by
        simp only [S, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        push_cast
        have h2 : ((2 * n + 1).toNat : ℝ) = ((2 * n + 1 : ℤ) : ℝ) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
        rw [show n + 1 - -n = 2 * n + 1 by ring, h2]
        push_cast; ring
    _ ≤ (2 * ρ + 1) ^ 4 := by
        have h1 : (n : ℝ) ≤ ρ := Int.floor_le ρ
        have h0 : (0 : ℝ) ≤ n := by exact_mod_cast hn
        push_cast
        exact pow_le_pow_left₀ (by linarith) (by linarith) 4

/-- **The dominating function** of the sums over two vertices: exponential decay in both configurations and the
cell point `y` of the second vertex in the ball of radius `ρ(1 + d₁ + d₂)`. -/
def domFn (b : ℕ) {k₁ k₂ : ℕ} (a ρ : ℝ) (q : Cfg0 N b k₁ × (Pt ℤ × Cfg0 N b k₂)) : ℝ :=
  Real.exp (-(a * (cfgDist b q.1.1 + cfgDist b q.2.2.1))) *
    if enorm4 (ptR q.2.1) ≤ ρ * (1 + cfgDist b q.1.1 + cfgDist b q.2.2.1) then 1 else 0

theorem domFn_nonneg {k₁ k₂ : ℕ} (a ρ : ℝ) (q : Cfg0 N b k₁ × (Pt ℤ × Cfg0 N b k₂)) : 0 ≤ domFn b a ρ q := by
  unfold domFn
  split_ifs <;> simp [Real.exp_nonneg]

/-- The sum over `y` at fixed configurations. -/
theorem domFn_y {k₁ k₂ : ℕ} {a ρ : ℝ} (hρ : 0 ≤ ρ) (c₁ : Cfg0 N b k₁) (c : Cfg0 N b k₂) :
    Summable (fun y : Pt ℤ => domFn b a ρ (c₁, (y, c))) ∧
    ∑' y : Pt ℤ, domFn b a ρ (c₁, (y, c)) ≤ (2 * ρ + 1) ^ 4 *
      (((1 + cfgDist b c₁.1) ^ 4 * Real.exp (-(a * cfgDist b c₁.1))) *
        ((1 + cfgDist b c.1) ^ 4 * Real.exp (-(a * cfgDist b c.1)))) := by
  have h1 := cfgDist_nonneg (b := b) c₁.1
  have h2 := cfgDist_nonneg (b := b) c.1
  have hr : 0 ≤ ρ * (1 + cfgDist b c₁.1 + cfgDist b c.1) := by positivity
  obtain ⟨hs, ht⟩ := box_count hr
  have e : (fun y : Pt ℤ => domFn b a ρ (c₁, (y, c))) = fun y =>
      Real.exp (-(a * (cfgDist b c₁.1 + cfgDist b c.1))) *
        if enorm4 (ptR y) ≤ ρ * (1 + cfgDist b c₁.1 + cfgDist b c.1) then 1 else 0 := rfl
  rw [e]
  refine ⟨hs.mul_left _, ?_⟩
  rw [tsum_mul_left]
  calc Real.exp (-(a * (cfgDist b c₁.1 + cfgDist b c.1))) *
        ∑' y : Pt ℤ, (if enorm4 (ptR y) ≤ ρ * (1 + cfgDist b c₁.1 + cfgDist b c.1) then (1 : ℝ) else 0)
      ≤ Real.exp (-(a * (cfgDist b c₁.1 + cfgDist b c.1))) *
          (2 * (ρ * (1 + cfgDist b c₁.1 + cfgDist b c.1)) + 1) ^ 4 :=
        mul_le_mul_of_nonneg_left ht (Real.exp_nonneg _)
    _ ≤ Real.exp (-(a * (cfgDist b c₁.1 + cfgDist b c.1))) *
          ((2 * ρ + 1) ^ 4 * ((1 + cfgDist b c₁.1) ^ 4 * (1 + cfgDist b c.1) ^ 4)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
        rw [← mul_pow, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ 4
        nlinarith [mul_nonneg h1 h2, mul_nonneg hρ (mul_nonneg h1 h2)]
    _ = _ := by
        rw [show -(a * (cfgDist b c₁.1 + cfgDist b c.1)) = -(a * cfgDist b c₁.1) + -(a * cfgDist b c.1) by ring,
          Real.exp_add]
        ring

/-- **The dominating function is summable**, with the sum at most `M(2ρ+1)⁴`. -/
theorem domFn_summable (hb : 1 ≤ b) (k₁ k₂ : ℕ) {a : ℝ} (ha : 0 < a) : ∃ M : ℝ, ∀ ρ : ℝ, 0 ≤ ρ →
    Summable (domFn (N := N) b (k₁ := k₁) (k₂ := k₂) a ρ) ∧
      ∑' q, domFn (N := N) b (k₁ := k₁) (k₂ := k₂) a ρ q ≤ M * (2 * ρ + 1) ^ 4 := by
  obtain ⟨C, hC0, hC⟩ := poly_exp_le 4 ha
  obtain ⟨M₁, hs₁, ht₁⟩ := count_cfg (N := N) hb k₁ (a := a / 2) (by positivity)
  obtain ⟨M₂, hs₂, ht₂⟩ := count_cfg (N := N) hb k₂ (a := a / 2) (by positivity)
  refine ⟨C * M₁ * (C * M₂), fun ρ hρ => ?_⟩
  set G₁ : Cfg0 N b k₁ → ℝ := fun c => Real.exp (-(a / 2 * cfgDist b c.1))
  set G₂ : Cfg0 N b k₂ → ℝ := fun c => Real.exp (-(a / 2 * cfgDist b c.1))
  have hP : ∀ {k : ℕ} (c : Cfg0 N b k), (1 + cfgDist b c.1) ^ 4 * Real.exp (-(a * cfgDist b c.1)) ≤
      C * Real.exp (-(a / 2 * cfgDist b c.1)) := fun c => hC _ (cfgDist_nonneg c.1)
  -- the sum over `(c, y)` at fixed `c₁`
  set E : Cfg0 N b k₂ × Pt ℤ ≃ Pt ℤ × Cfg0 N b k₂ := Equiv.prodComm _ _
  have hin : ∀ c₁ : Cfg0 N b k₁, Summable (fun p : Pt ℤ × Cfg0 N b k₂ => domFn b a ρ (c₁, p)) ∧
      ∑' p : Pt ℤ × Cfg0 N b k₂, domFn b a ρ (c₁, p) ≤ (2 * ρ + 1) ^ 4 * (C * G₁ c₁) * (C * M₂) := by
    intro c₁
    have hF0 : 0 ≤ fun p : Cfg0 N b k₂ × Pt ℤ => domFn b a ρ (c₁, E p) := fun p => domFn_nonneg a ρ _
    have hbd : ∀ c : Cfg0 N b k₂, ∑' y : Pt ℤ, domFn b a ρ (c₁, E (c, y)) ≤
        (2 * ρ + 1) ^ 4 * (C * G₁ c₁) * C * G₂ c := by
      intro c
      refine (domFn_y hρ c₁ c).2.trans ?_
      have h4 : (0 : ℝ) ≤ (2 * ρ + 1) ^ 4 := by positivity
      have hG : 0 ≤ C * G₁ c₁ := mul_nonneg hC0 (Real.exp_nonneg _)
      have := mul_le_mul_of_nonneg_left (mul_le_mul (hP c₁) (hP c) (mul_nonneg (by positivity)
        (Real.exp_nonneg _)) hG) h4
      calc _ ≤ (2 * ρ + 1) ^ 4 * ((C * G₁ c₁) * (C * G₂ c)) := this
        _ = _ := by ring
    have hsum : Summable (fun c : Cfg0 N b k₂ => ∑' y : Pt ℤ, domFn b a ρ (c₁, E (c, y))) :=
      Summable.of_nonneg_of_le (fun c => tsum_nonneg fun y => domFn_nonneg a ρ _) hbd
        (hs₂.mul_left ((2 * ρ + 1) ^ 4 * (C * G₁ c₁) * C))
    have hS : Summable (fun p : Cfg0 N b k₂ × Pt ℤ => domFn b a ρ (c₁, E p)) :=
      (summable_prod_of_nonneg hF0).mpr ⟨fun c => (domFn_y hρ c₁ c).1, hsum⟩
    refine ⟨(E.summable_iff (f := fun p => domFn b a ρ (c₁, p))).mp hS, ?_⟩
    rw [← E.tsum_eq (fun p => domFn b a ρ (c₁, p))]
    rw [hS.tsum_prod' fun c => (domFn_y hρ c₁ c).1]
    calc ∑' c : Cfg0 N b k₂, ∑' y : Pt ℤ, domFn b a ρ (c₁, E (c, y))
        ≤ ∑' c : Cfg0 N b k₂, (2 * ρ + 1) ^ 4 * (C * G₁ c₁) * C * G₂ c :=
          Summable.tsum_le_tsum hbd hsum (hs₂.mul_left _)
      _ ≤ (2 * ρ + 1) ^ 4 * (C * G₁ c₁) * (C * M₂) := by
          rw [tsum_mul_left]
          have hK : 0 ≤ (2 * ρ + 1) ^ 4 * (C * G₁ c₁) * C :=
            mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hC0 (Real.exp_nonneg _))) hC0
          have := mul_le_mul_of_nonneg_left ht₂ hK
          calc _ ≤ (2 * ρ + 1) ^ 4 * (C * G₁ c₁) * C * M₂ := this
            _ = _ := by ring
  have hF0 : 0 ≤ domFn (N := N) b (k₁ := k₁) (k₂ := k₂) a ρ := fun q => domFn_nonneg a ρ q
  have hout : Summable (fun c₁ : Cfg0 N b k₁ => ∑' p : Pt ℤ × Cfg0 N b k₂, domFn b a ρ (c₁, p)) :=
    Summable.of_nonneg_of_le (fun c₁ => tsum_nonneg fun p => domFn_nonneg a ρ _) (fun c₁ => (hin c₁).2)
      (((hs₁.mul_left C).mul_left _).mul_right _)
  have hS : Summable (domFn (N := N) b (k₁ := k₁) (k₂ := k₂) a ρ) :=
    (summable_prod_of_nonneg hF0).mpr ⟨fun c₁ => (hin c₁).1, hout⟩
  refine ⟨hS, ?_⟩
  rw [hS.tsum_prod' fun c₁ => (hin c₁).1]
  calc ∑' c₁ : Cfg0 N b k₁, ∑' p : Pt ℤ × Cfg0 N b k₂, domFn b a ρ (c₁, p)
      ≤ ∑' c₁ : Cfg0 N b k₁, (2 * ρ + 1) ^ 4 * (C * G₁ c₁) * (C * M₂) :=
        Summable.tsum_le_tsum (fun c₁ => (hin c₁).2) hout (((hs₁.mul_left C).mul_left _).mul_right _)
    _ ≤ C * M₁ * (C * M₂) * (2 * ρ + 1) ^ 4 := by
        rw [tsum_mul_right, tsum_mul_left, tsum_mul_left]
        have : (2 * ρ + 1) ^ 4 * (C * ∑' c, G₁ c) * (C * M₂) ≤ (2 * ρ + 1) ^ 4 * (C * M₁) * (C * M₂) := by
          have hM2 : 0 ≤ C * M₂ := mul_nonneg hC0 ((tsum_nonneg fun _ => Real.exp_nonneg _).trans ht₂)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ht₁ hC0) (by positivity)) hM2
        linarith

end YMFlow.M3.Proofs.TwoVertices
