module

public import YMFlow.M3.Statements.Joint.Retained
public import YMFlow.Lib.Ward.RV8
public import YMFlow.Lib.Ward.RP1
public import YMFlow.Lib.Misc.RL2

/-!
# x.retained, stage A1: absolute convergence of a product of vertices and lines

`Anch p₀ L F`: the family `F` decays exponentially in the distance from `p₀` of each of the points of `L`. `Att r L g`: the factor `g`
decays from its root `r`, with a constant of polynomial growth. A factor whose root is one of the points of `L` may be attached
(`Anch.mul`); if the points of `L` determine the index, the family is absolutely summable (`Anch.sm`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow YMFlow.M3 YMFlow.Lib.Ward
open YMFlow.Lib.Misc (enorm4_nonneg)

variable {N : ℕ}

/-! ## Attaching factors -/

section Cls

variable {ι : Type}

/-- Exponential decay in the distance of every point of `L` from `p₀`. -/
def Anch (p₀ : Dir → ℝ) (L : Set (ι → Dir → ℝ)) (F : ι → T3) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ q ∈ L, n3 (F i) ≤ C * Real.exp (-(c * enorm4 (q i - p₀)))

/-- Exponential decay in the distance of every point of `L` from the root `r`, polynomial growth in the root. -/
def Att (r : ι → Dir → ℝ) (L : Set (ι → Dir → ℝ)) (g : ι → T3) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ i, ∀ q ∈ L,
    n3 (g i) ≤ C * (1 + enorm4 (r i)) ^ K * Real.exp (-(c * enorm4 (q i - r i)))

theorem Anch.one (p₀ : Dir → ℝ) : Anch p₀ {fun _ : ι => p₀} fun _ => 1 := by
  refine ⟨1, one_pos, 1, zero_le_one, fun i q hq => ?_⟩
  rw [Set.mem_singleton_iff.1 hq, sub_self, YMFlow.Lib.Misc.enorm4_zero]
  simp [n3]

/-- The polynomial weight of a point at a small distance is absorbed by the exponential. -/
theorem weight_le {c : ℝ} (hc : 0 < c) (p₀ : Dir → ℝ) (K : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ r : Dir → ℝ,
    (1 + enorm4 r) ^ K ≤ A * Real.exp (c * enorm4 (r - p₀)) := by
  obtain ⟨A, hA0, hA⟩ := YMFlow.Lib.Series.one_add_pow_le_exp hc K
  have h0 := enorm4_nonneg p₀
  refine ⟨(1 + enorm4 p₀) ^ K * A, by positivity, fun r => ?_⟩
  have h1 := YMFlow.Lib.Misc.enorm4_le_add r p₀
  have hd := enorm4_nonneg (r - p₀)
  have hr := enorm4_nonneg r
  calc (1 + enorm4 r) ^ K ≤ ((1 + enorm4 p₀) * (1 + enorm4 (r - p₀))) ^ K := pow_le_pow_left₀ (by positivity) (by nlinarith) _
    _ = (1 + enorm4 p₀) ^ K * (1 + enorm4 (r - p₀)) ^ K := mul_pow _ _ _
    _ ≤ (1 + enorm4 p₀) ^ K * (A * Real.exp (c * enorm4 (r - p₀))) := mul_le_mul_of_nonneg_left (hA _ hd) (by positivity)
    _ = _ := by ring

/-- **A further factor**, whose root is one of the points reached so far. -/
theorem Anch.mul {p₀ : Dir → ℝ} {L L' : Set (ι → Dir → ℝ)} {F g : ι → T3} {r : ι → Dir → ℝ} (hF : Anch p₀ L F) (hr : r ∈ L)
    (hg : Att r L' g) (hr' : r ∈ L') : Anch p₀ (L ∪ L') fun i => F i * g i := by
  obtain ⟨c, hc, C, hC, hF⟩ := hF
  obtain ⟨c', hc', C', hC', K, hg⟩ := hg
  obtain ⟨A, hA0, hA⟩ := weight_le (half_pos hc) p₀ K
  have hm : 0 < min (c / 2) c' := lt_min (half_pos hc) hc'
  refine ⟨min (c / 2) c', hm, C * (C' * A), by positivity, fun i q hq => ?_⟩
  set a := enorm4 (r i - p₀) with ha
  set d := enorm4 (q i - p₀) with hd
  have ha0 : 0 ≤ a := enorm4_nonneg _
  have hd0 : 0 ≤ d := enorm4_nonneg _
  have m1 : min (c / 2) c' ≤ c / 2 := min_le_left _ _
  have m2 : min (c / 2) c' ≤ c' := min_le_right _ _
  have fin : ∀ E₁ E₂ : ℝ, n3 (F i) ≤ C * Real.exp E₁ → n3 (g i) ≤ C' * (1 + enorm4 (r i)) ^ K * Real.exp E₂ →
      E₁ + c / 2 * a + E₂ ≤ -(min (c / 2) c' * d) → n3 (F i * g i) ≤ C * (C' * A) * Real.exp (-(min (c / 2) c' * d)) :=
    fun E₁ E₂ h1 h2 hE => by
      calc n3 (F i * g i) ≤ n3 (F i) * n3 (g i) := n3_mul_le _ _
        _ ≤ (C * Real.exp E₁) * (C' * (A * Real.exp (c / 2 * a)) * Real.exp E₂) := by
            refine mul_le_mul h1 (h2.trans ?_) (n3_nonneg _) (by positivity)
            have := hA (r i)
            gcongr
        _ = C * (C' * A) * Real.exp (E₁ + c / 2 * a + E₂) := by rw [Real.exp_add, Real.exp_add]; ring
        _ ≤ _ := by gcongr
  rcases hq with hq | hq
  · have g0 := hg i r hr'
    rw [sub_self, YMFlow.Lib.Misc.enorm4_zero, mul_zero, neg_zero] at g0
    rcases le_total a d with h | h
    · exact fin _ 0 (hF i q hq) g0 (by nlinarith)
    · exact fin _ 0 (hF i r hr) g0 (by nlinarith)
  · have h4 : d ≤ enorm4 (q i - r i) + a := by
      have := YMFlow.Lib.Taylor.enorm4_add_le (q i - r i) (r i - p₀)
      rwa [sub_add_sub_cancel] at this
    have h5 := enorm4_nonneg (q i - r i)
    exact fin _ _ (hF i r hr) (hg i q hq) (by nlinarith)

theorem Att.mono {r : ι → Dir → ℝ} {L L' : Set (ι → Dir → ℝ)} {g : ι → T3} (h : Att r L g) (hL : L' ⊆ L) : Att r L' g := by
  obtain ⟨c, hc, C, hC, K, h⟩ := h
  exact ⟨c, hc, C, hC, K, fun i q hq => h i q (hL hq)⟩

end Cls

/-! ## Lines -/

/-- A line: exponential decay in the distance of its two ends, polynomial growth. -/
def LineD {α β : Type} (pa : α → Dir → ℝ) (pb : β → Dir → ℝ) (A : α → β → T3) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ a b,
    n3 (A a b) ≤ C * ((1 + enorm4 (pa a)) ^ K * (1 + enorm4 (pb b)) ^ K) * Real.exp (-(c * enorm4 (pa a - pb b)))

theorem LineD.symm {α β : Type} {pa : α → Dir → ℝ} {pb : β → Dir → ℝ} {A : α → β → T3} (h : LineD pa pb A) :
    LineD pb pa fun b a => A a b := by
  obtain ⟨c, hc, C, hC, K, h⟩ := h
  refine ⟨c, hc, C, hC, K, fun b a => (h a b).trans (le_of_eq ?_)⟩
  rw [YMFlow.Lib.Misc.enorm4_sub_comm, mul_comm ((1 + enorm4 (pa a)) ^ K)]

/-- A line attached at its first end. -/
theorem LineD.att {ι α β : Type} {pa : α → Dir → ℝ} {pb : β → Dir → ℝ} {A : α → β → T3} (h : LineD pa pb A) (a : ι → α) (b : ι → β) :
    Att (fun i => pa (a i)) {fun i => pa (a i), fun i => pb (b i)} fun i => A (a i) (b i) := by
  obtain ⟨c, hc, C, hC, K, h⟩ := h
  obtain ⟨B, hB0, hB⟩ := YMFlow.Lib.Series.one_add_pow_le_exp (half_pos hc) K
  refine ⟨c / 2, half_pos hc, C * B, by positivity, K + K, fun i q hq => ?_⟩
  have hp := enorm4_nonneg (pa (a i))
  have hb := enorm4_nonneg (pb (b i))
  set d := enorm4 (pa (a i) - pb (b i)) with hd
  have hd0 : 0 ≤ d := enorm4_nonneg _
  have h1 : (1 + enorm4 (pb (b i))) ^ K ≤ (1 + enorm4 (pa (a i))) ^ K * (B * Real.exp (c / 2 * d)) := by
    have h2 := YMFlow.Lib.Misc.enorm4_le_add (pb (b i)) (pa (a i))
    rw [YMFlow.Lib.Misc.enorm4_sub_comm, ← hd] at h2
    calc (1 + enorm4 (pb (b i))) ^ K ≤ ((1 + enorm4 (pa (a i))) * (1 + d)) ^ K := pow_le_pow_left₀ (by positivity) (by nlinarith) _
      _ = (1 + enorm4 (pa (a i))) ^ K * (1 + d) ^ K := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB _ hd0) (by positivity)
  have h3 : n3 (A (a i) (b i)) ≤ C * B * (1 + enorm4 (pa (a i))) ^ (K + K) * Real.exp (-(c / 2 * d)) := by
    have e : Real.exp (-(c / 2 * d)) = Real.exp (c / 2 * d) * Real.exp (-(c * d)) := by rw [← Real.exp_add]; congr 1; ring
    refine (h (a i) (b i)).trans ?_
    rw [e, pow_add]
    calc _ ≤ C * ((1 + enorm4 (pa (a i))) ^ K * ((1 + enorm4 (pa (a i))) ^ K * (B * Real.exp (c / 2 * d)))) * Real.exp (-(c * d)) := by
          gcongr
      _ = _ := by ring
  refine h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (half_pos hc).le)))
    (by positivity))
  rcases hq with rfl | hq
  · rw [sub_self, YMFlow.Lib.Misc.enorm4_zero]; exact hd0
  · rw [Set.mem_singleton_iff.1 hq, YMFlow.Lib.Misc.enorm4_sub_comm]

/-- A line attached at its second end. -/
theorem LineD.att' {ι α β : Type} {pa : α → Dir → ℝ} {pb : β → Dir → ℝ} {A : α → β → T3} (h : LineD pa pb A) (a : ι → α) (b : ι → β) :
    Att (fun i => pb (b i)) {fun i => pb (b i), fun i => pa (a i)} fun i => A (a i) (b i) := h.symm.att b a

/-! ## The labels -/

/-- The position of a label of a joint site. -/
def ps (b : ℕ) (s : JSlot N) : Dir → ℝ := (jointSiteSites b).pos s.1

/-- The labels of the joint sites at a bounded distance are summable. -/
theorem summable_lab {b : ℕ} (hb : 0 < b) {c : ℝ} (hc : 0 < c) (p₀ : Dir → ℝ) :
    Summable fun s : JSlot N => Real.exp (-(c * enorm4 (ps b s - p₀))) := by
  have h := (summable_sites (sok_jointSite hb) (finCell_jointSite hb) hc p₀).mul_of_nonneg
    (Summable.of_finite (f := fun _ : LieIdx N => (1 : ℝ))) (fun _ => (Real.exp_pos _).le) fun _ => zero_le_one
  exact h.congr fun s => mul_one _

/-- **Absolute summability**: the points of `L` determine the index. -/
theorem Anch.sm {ι : Type} {b : ℕ} (hb : 0 < b) {p₀ : Dir → ℝ} {L : Set (ι → Dir → ℝ)} {F : ι → T3} (hF : Anch p₀ L F) {M : ℕ}
    (e : ι → Fin (M + 1) → JSlot N) (he : Function.Injective e) (hL : ∀ r, (fun i => ps b (e i r)) ∈ L) : Sm F := by
  obtain ⟨c, hc, C, hC, hF⟩ := hF
  have hM : (0 : ℝ) < (M + 1 : ℕ) := by positivity
  have hs := YMFlow.Lib.Series.summable_pi_prod_TaylorRules _ (summable_lab (N := N) hb (div_pos hc hM) p₀)
    (fun _ => (Real.exp_pos _).le) (M + 1)
  refine Sm.of_le ((hs.comp_injective he).mul_left C) fun i => ?_
  obtain ⟨r, -, hr⟩ := Finset.exists_max_image Finset.univ (fun r => enorm4 (ps b (e i r) - p₀)) ⟨0, Finset.mem_univ _⟩
  refine (hF i _ (hL r)).trans (mul_le_mul_of_nonneg_left ?_ hC)
  show _ ≤ ∏ r, Real.exp (-(c / (M + 1 : ℕ) * enorm4 (ps b (e i r) - p₀)))
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.2 ?_
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ hM, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  have := Finset.sum_le_card_nsmul Finset.univ (fun r => enorm4 (ps b (e i r) - p₀)) _ hr
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

/-- A vertex attached at one of its slots. -/
theorem att_vert {ι S : Type} {X : Lie N} {dS : SiteData S} {m : ℕ} {V : (Fin m → S × LieIdx N) → T3}
    (h : VOk X dS fun (_ : Unit) => V) (hF : SOk dS) (hE : FinCell dS) (cfg : ι → Fin m → S × LieIdx N) (r₀ : Fin m) :
    Att (fun i => dS.pos (cfg i r₀).1) (Set.range fun r i => dS.pos (cfg i r).1) fun i => V (cfg i) := by
  obtain ⟨c, hc, C, hC, K, h⟩ := h.dec_unif hF hE
  refine ⟨c, hc, C, hC, K, fun i q hq => ?_⟩
  obtain ⟨r, rfl⟩ := hq
  exact h () (fun r => (cfg i r).1) (fun r => (cfg i r).2) r₀ r

end YMFlow.M3.Proofs.Retained
