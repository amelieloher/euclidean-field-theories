module

public import YMFlow.M2.Proofs.PertConv.Amh
import YMFlow.Lib.Misc.Misc12

/-!
# x.pertconv, helper: the induction over the pairs (08:344-372)

The pairs `(h,l)`, `1 ≤ l`, `l + 2h ≤ 2q + 3`, ordered by the weight and then by decreasing `l`
(rank `(l+2h)(2q+4) + (2q+4-l)`). `l = 1`: zero; `(0,2)`: `K_{m+1}`; otherwise `Ḡ_m = 0` (`l = 2`, with the
predicate of l.scaling (ii)) or the form of l.actions (`l ≥ 3`, l.scaling (i)).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.PertConv

open YMFlow

variable {N : ℕ} {ε : ℝ}

namespace Setup

variable {K : Construction N ε} (S : Setup N ε K)

/-- One pair of degree `l ≥ 2` and weight `≥ 1`. -/
theorem pair_conv {h l : ℕ} (hl : 2 ≤ l) (hw1 : 1 ≤ l + 2 * h - 2) (hq : l + 2 * h ≤ 2 * S.q + 3)
    {ν : ℝ} (hν : 0 < ν)
    (hLow : ∀ h' l', 2 ≤ l' → l' + 2 * h' < l + 2 * h → ConvF ν fun m => S.G m h' l')
    (hSame : ∀ h' l', l' + 2 * h' = l + 2 * h → l < l' → ConvF ν fun m => S.G m h' l')
    (hA : ∀ i, 1 ≤ i → i ≤ h → ConvR fun m => S.a m i) : ∃ ν', 0 < ν' ∧ ConvF ν' fun m => S.G m h l := by
  rcases Nat.lt_or_ge l 3 with h3 | h3
  · obtain rfl : l = 2 := by omega
    exact S.step_conv le_rfl hw1 hq Gz hν (by simpa [Gz] using ConvF.zero (N := N) (l := 2) ν)
      (fun _ => ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩) hLow hSame hA (fun F G => P2.sub)
      (pullP_two S.hSA.2.1) fun m => by simpa [Gz] using S.G_P2 m h (by omega)
  · obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
    obtain ⟨Gb, ⟨νb, hνb, hGb⟩, hGbp, hvan⟩ := S.bar_three h n (by omega) hν
      fun l' h2 hl' => hLow h l' h2 (by omega)
    exact S.step_conv hl hw1 hq Gb (lt_min hν hνb) (hGb.mono (min_le_right _ _)) hGbp
      (fun h' l' a b => (hLow h' l' a b).mono (min_le_left _ _))
      (fun h' l' a b => (hSame h' l' a b).mono (min_le_left _ _)) hA (fun F G => P3.sub)
      (pullP_three S.hSA.1 (by omega)) fun m => ⟨Lib.Misc.transInv_sub (S.G_transInv m h _) (hGbp m).2, hvan m⟩

/-- The rank of a pair. -/
def rk (q h l : ℕ) : ℕ := (l + 2 * h) * (2 * q + 4) + (2 * q + 4 - l)

theorem rk_lt_of_weight {q h l h' l' : ℕ} (hq : l + 2 * h ≤ 2 * q + 3) (hlt : l' + 2 * h' < l + 2 * h) :
    rk q h' l' < rk q h l := by
  unfold rk
  have := Nat.mul_le_mul_right (2 * q + 4) (show l' + 2 * h' + 1 ≤ l + 2 * h by omega)
  rw [Nat.add_mul, one_mul] at this
  omega

theorem rk_lt_of_same {q h l h' l' : ℕ} (hq : l' + 2 * h' ≤ 2 * q + 3) (he : l' + 2 * h' = l + 2 * h)
    (hlt : l < l') : rk q h' l' < rk q h l := by
  unfold rk
  rw [he]
  omega

/-- The pairs of smaller rank. -/
def lower (q : ℕ) (r : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (q + 2) ×ˢ Finset.range (2 * q + 4)).filter fun x =>
    1 ≤ x.2 ∧ x.2 + 2 * x.1 ≤ 2 * q + 3 ∧ rk q x.1 x.2 < r

theorem mem_lower {q r h l : ℕ} (h1 : 1 ≤ l) (hq : l + 2 * h ≤ 2 * q + 3) (hr : rk q h l < r) :
    (h, l) ∈ lower q r := by
  simp only [lower, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- **All pairs converge.** -/
theorem all_pairs : ∀ r h l, 1 ≤ l → l + 2 * h ≤ 2 * S.q + 3 → rk S.q h l = r →
    ∃ ν, 0 < ν ∧ ConvF ν fun m => S.G m h l := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro h l hl1 hq hr
  have ih' : ∀ x ∈ lower S.q r, ∃ ν, 0 < ν ∧ ConvF ν fun m => S.G m x.1 x.2 := fun x hx => by
    simp only [lower, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    exact ih _ hx.2.2.2 x.1 x.2 hx.2.1 hx.2.2.1 rfl
  obtain ⟨ν, hν, hT⟩ := common_rate (lower S.q r) (d := fun x => x.2)
    (fun x m => S.G m x.1 x.2) ih'
  rcases Nat.lt_or_ge l 2 with h2 | h2
  · obtain rfl : l = 1 := by omega
    exact S.conv_l1 h
  by_cases h02 : l + 2 * h = 2
  · obtain ⟨rfl, rfl⟩ : l = 2 ∧ h = 0 := by omega
    exact S.conv_02
  have hLow : ∀ h' l', 2 ≤ l' → l' + 2 * h' < l + 2 * h → ConvF ν fun m => S.G m h' l' :=
    fun h' l' a b => hT (h', l') (mem_lower (by omega) (by omega) (hr ▸ rk_lt_of_weight hq b))
  have hSame : ∀ h' l', l' + 2 * h' = l + 2 * h → l < l' → ConvF ν fun m => S.G m h' l' :=
    fun h' l' a b => hT (h', l') (mem_lower (by omega) (by omega) (hr ▸ rk_lt_of_same (by omega) a b))
  have hA : ∀ i, 1 ≤ i → i ≤ h → ConvR fun m => S.a m i := fun i hi1 hih =>
    S.a_conv hi1 (by omega) hν
      (fun h' l' a b => hLow h' l' a (by omega))
      (fun h' l' a b => by
        rcases Nat.lt_or_ge (l' + 2 * h') (l + 2 * h) with c | c
        · exact hLow h' l' (by omega) c
        · exact hSame h' l' (by omega) (by omega))
  exact S.pair_conv h2 (by omega) hq hν hLow hSame hA

end Setup

end YMFlow.M2.Proofs.PertConv
