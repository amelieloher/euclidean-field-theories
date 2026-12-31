module

public import YMFlow.M2.Proofs.PertConv.Step
import YMFlow.Lib.OneStep.OneStep02

/-!
# x.pertconv, helper: one pair `(h,l)`, `l ≥ 2`, weight `≥ 1` (08:354-372)

`F̃_m` converges (l.graphs, the earlier pairs and the numbers `a_{·,i}`, `i ≤ h`), so `F_m` converges by the
recursion (l.scaling), and `G_{m,h,l} = F_m + Ḡ_m` converges.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.PertConv

open YMFlow

variable {N : ℕ} {ε : ℝ}

theorem ConvF.fin {l : ℕ} {ν : ℝ} {X : ℕ → Form N l} (h : ConvF ν X) (m : ℕ) : (X m).wnorm ν ≠ ⊤ := by
  obtain ⟨C, c, -, -, h1, -⟩ := h
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h1 m)

namespace Setup

variable {K : Construction N ε} (S : Setup N ε K)

/-- The hypothesis of l.graphs in the form of `gbar_prime`. -/
theorem ih_graphs {h l : ℕ} {ν : ℝ}
    (hLow : ∀ h' l', 2 ≤ l' → l' + 2 * h' < l + 2 * h → ConvF ν fun m => S.G m h' l')
    (hSame : ∀ h' l', l' + 2 * h' = l + 2 * h → l < l' → ConvF ν fun m => S.G m h' l') :
    ∀ h' l', h' ≤ S.q → 2 ≤ l' → 1 ≤ l' + 2 * h' - 2 →
      (l' + 2 * h' - 2 < l + 2 * h - 2 ∨ (l' + 2 * h' - 2 = l + 2 * h - 2 ∧ l < l')) →
        ConvF ν fun m => S.G m h' l' := fun h' l' _ h2 _ h3 => by
  rcases h3 with h3 | ⟨h3, h4⟩
  · exact hLow h' l' h2 (by omega)
  · exact hSame h' l' (by omega) h4

theorem ft_conv {h l : ℕ} (hl : 2 ≤ l) (hw1 : 1 ≤ l + 2 * h - 2) (hq : l + 2 * h ≤ 2 * S.q + 3)
    (Gb : ℕ → (l : ℕ) → Form N l) {ν : ℝ} (hν : 0 < ν) (hGb : ConvF ν fun m => Gb m l)
    (hGbp : ∀ m, (Gb m l).IsSymm ∧ (Gb m l).TransInv)
    (hLow : ∀ h' l', 2 ≤ l' → l' + 2 * h' < l + 2 * h → ConvF ν fun m => S.G m h' l')
    (hSame : ∀ h' l', l' + 2 * h' = l + 2 * h → l < l' → ConvF ν fun m => S.G m h' l')
    (hA : ∀ i, 1 ≤ i → i ≤ h → ConvR fun m => S.a m i) :
    ∃ ν', 0 < ν' ∧ ConvF ν' (S.Ft h l Gb) := by
  obtain ⟨νp, hνp, hp⟩ := S.gbar_prime hl hw1 hq Gb hν hGb hGbp (S.ih_graphs hLow hSame)
  have hsum : ConvF ν fun m => ∑ i ∈ Finset.range h,
      M2.coupCoeff S.q (S.a m) (h - (i + 1)) (i + 1) • S.G (m + 1) (h - (i + 1)) l :=
    ConvF.sum (Finset.range h) (fun i m => M2.coupCoeff S.q (S.a m) (h - (i + 1)) (i + 1) •
      S.G (m + 1) (h - (i + 1)) l) fun i hi => by
      rw [Finset.mem_range] at hi
      exact ConvF.smul (coup_conv S.q _ (i + 1) (by omega) S.a fun j h1 h2 => hA j h1 (by omega))
        (hLow (h - (i + 1)) l hl (by omega)).shift
  refine ⟨min νp ν, lt_min hνp hν, ?_⟩
  exact ((hp.mono (min_le_left _ _)).sub (hsum.mono (min_le_right _ _))).sub
    (hGb.shift.mono (min_le_right _ _))

/-- **The step for one pair.** -/
theorem step_conv {h l : ℕ} (hl : 2 ≤ l) (hw1 : 1 ≤ l + 2 * h - 2) (hq : l + 2 * h ≤ 2 * S.q + 3)
    (Gb : ℕ → (l : ℕ) → Form N l) {ν : ℝ} (hν : 0 < ν) (hGb : ConvF ν fun m => Gb m l)
    (hGbp : ∀ m, (Gb m l).IsSymm ∧ (Gb m l).TransInv)
    (hLow : ∀ h' l', 2 ≤ l' → l' + 2 * h' < l + 2 * h → ConvF ν fun m => S.G m h' l')
    (hSame : ∀ h' l', l' + 2 * h' = l + 2 * h → l < l' → ConvF ν fun m => S.G m h' l')
    (hA : ∀ i, 1 ≤ i → i ≤ h → ConvR fun m => S.a m i) {P : Form N l → Prop}
    (hPsub : ∀ F G, P F → P G → P (F - G)) (hPull : PullP K.params P)
    (hP : ∀ m, P (S.G m h l - Gb m l)) : ∃ ν', 0 < ν' ∧ ConvF ν' fun m => S.G m h l := by
  have hGbfin : ∀ m, ∃ ν, 0 < ν ∧ (Gb m l).wnorm ν ≠ ⊤ := fun m => ⟨ν, hν, hGb.fin m⟩
  obtain ⟨νt, hνt, hFt⟩ := S.ft_conv hl hw1 hq Gb hν hGb hGbp hLow hSame hA
  set ν0 := min (min νt ν) (S.c 0 / 2)
  have hν0 : 0 < ν0 := lt_min (lt_min hνt hν) (by linarith [S.c_pos 0])
  have hfin : ∀ m, ∃ ν', 0 < ν' ∧ (S.G m h l - Gb m l).wnorm ν' ≠ ⊤ := fun m =>
    ⟨min (S.c m / 2) ν, lt_min (by linarith [S.c_pos m]) hν, ne_top_of_le_ne_top
      (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top (S.G_fin m h l) (Lib.OneStep.wnorm_mono_Actions _ (min_le_left _ _)),
        ne_top_of_le_ne_top (hGb.fin m) (Lib.OneStep.wnorm_mono_Actions _ (min_le_right _ _))⟩) (Lib.OneStep.wnorm_sub_le _ _ _)⟩
  have hF0 : (S.G 0 h l - Gb 0 l).wnorm ν0 ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top (S.G_fin 0 h l) (Lib.OneStep.wnorm_mono_Actions _ (min_le_right _ _)),
      ne_top_of_le_ne_top (hGb.fin 0) (Lib.OneStep.wnorm_mono_Actions _ ((min_le_left _ _).trans (min_le_right _ _)))⟩)
    (Lib.OneStep.wnorm_sub_le _ _ _)
  obtain ⟨ν1, hν1, hc⟩ := conv_of_rec S.hKm S.hFl S.hSA.2.2.2.2 (by omega : 0 < l) hPsub hPull
    (fun m => S.G m h l - Gb m l) (S.Ft h l Gb) hP hfin
    (S.rec_identity hl hw1 hq Gb (fun m => (hGbp m).1) hGbfin) hν0 hF0
    (hFt.mono ((min_le_left _ _).trans (min_le_left _ _)))
  refine ⟨min ν1 ν, lt_min hν1 hν, ?_⟩
  have := (hc.mono (min_le_left _ _)).add (hGb.mono (min_le_right _ _))
  simpa using this

end Setup

end YMFlow.M2.Proofs.PertConv
