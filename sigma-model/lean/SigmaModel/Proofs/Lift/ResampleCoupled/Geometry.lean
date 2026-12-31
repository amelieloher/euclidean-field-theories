module

public import SigmaModel.Proofs.Lift.ResampleCoupled.BlockProduct
public import SigmaModel.Proofs.Obs.Energy.BlockSites
public import SigmaModel.Proofs.Obs.EdgeLift.Forms
public import SigmaModel.Proofs.Exp.CentreChords.Values

/-! Affected blocks and the mean length test, L3830–L3835. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ResampleCoupled

variable {n : ℕ} (X : TorusChain) (G : StepGrid) (i : ℕ)

/-- The parent label of a fine site in the block decomposition. -/
noncomputable def parent (hG : G.IsLawful) (hX : (X.per i).IsCoarse G (X.per (i + 1)))
    (x : X.Grp i) : X.Grp (i + 1) :=
  ((ObsEnergy.blockSiteEquiv hG hX).symm x).1

theorem parent_siteOf (hG : G.IsLawful)
    (hX : (X.per i).IsCoarse G (X.per (i + 1))) (Y : X.Grp (i + 1)) (k : G.block) :
    parent X G i hG hX ((X.per i).siteOf G (X.per (i + 1)) Y k) = Y := by
  unfold parent
  rw [← ObsEnergy.blockSiteEquiv_apply hG hX (Y, k), Equiv.symm_apply_apply]

open Classical in
/-- Only the image of the affected fine sites can have distinct input blocks. -/
theorem readBlock_eq_of_not_mem (hG : G.IsLawful)
    (hX : (X.per i).IsCoarse G (X.per (i + 1))) (S : Finset (X.Grp i))
    (q q' : State (n := n) X i) (he : ∀ x ∉ S, q x = q' x)
    (Y : X.Grp (i + 1)) (hY : Y ∉ S.image (parent X G i hG hX)) :
    readBlock X G i q Y = readBlock X G i q' Y := by
  funext k
  apply he
  intro hk
  apply hY
  exact Finset.mem_image.mpr ⟨_, hk, parent_siteOf X G i hG hX Y k⟩

/-- Each input block has at most as many differing spins as the entire affected set. -/
theorem readBlock_card_le (hG : G.IsLawful)
    (hX : (X.per i).IsCoarse G (X.per (i + 1))) (S : Finset (X.Grp i))
    (q q' : State (n := n) X i) (he : ∀ x ∉ S, q x = q' x) (Y : X.Grp (i + 1)) :
    Nat.card {k : G.block // readBlock X G i q Y k ≠ readBlock X G i q' Y k} ≤ S.card := by
  classical
  let f : {k : G.block // readBlock X G i q Y k ≠ readBlock X G i q' Y k} → S :=
    fun k => ⟨(X.per i).siteOf G (X.per (i + 1)) Y k.val, by
      by_contra hk
      exact k.property (he _ hk)⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    have heq : ObsEnergy.blockSiteEquiv hG hX (Y, x.val) =
        ObsEnergy.blockSiteEquiv hG hX (Y, y.val) := by
      simp only [ObsEnergy.blockSiteEquiv_apply]
      exact congrArg Subtype.val h
    exact congrArg Prod.snd ((ObsEnergy.blockSiteEquiv hG hX).injective heq)
  simpa using Nat.card_le_card_of_injective f hf

open Classical in
/-- Forward edges whose base site lies in a prescribed block. -/
noncomputable def blockEdges (Y : X.Grp (i + 1)) : Finset (EdgeOf (X.Grp i)) :=
  (G.block.product Finset.univ).image fun p =>
    ((X.per i).siteOf G (X.per (i + 1)) Y p.1, p.2)

theorem blockEdges_card (Y : X.Grp (i + 1)) :
    (blockEdges X G i Y).card ≤ 2 * G.block.card := by
  classical
  unfold blockEdges
  exact Finset.card_image_le.trans (by simp [Finset.card_product, mul_comm])

private theorem edge_in_block (Y : X.Grp (i + 1)) (x : Lattice) (hx : x ∈ G.block)
    (d : Fin 2) : ((X.per i).siteOf G (X.per (i + 1)) Y x, d) ∈ blockEdges X G i Y := by
  classical
  exact Finset.mem_image.mpr ⟨(x,d), Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩

private theorem siteOf_step (Y : X.Grp (i + 1)) (x : Lattice) (d : Fin 2) :
    (X.per i).siteOf G (X.per (i + 1)) Y (x + unitStep d) =
      (X.per i).siteOf G (X.per (i + 1)) Y x + (X.per i).step d := by
  unfold Periods.siteOf Periods.step
  rw [← map_add]
  congr 1
  abel

private theorem path_edge_bound (Y : X.Grp (i + 1)) (q : State (n := n) X i)
    (δ : ℝ) (hδ : ∀ e ∈ blockEdges X G i Y, ‖(X.per i).diff q e‖ ≤ δ)
    (x y : Lattice) (hx : x ∈ G.block) (hy : y ∈ G.block)
    (hn : stepNorm (y - x) = 1) :
    ‖(q ((X.per i).siteOf G (X.per (i + 1)) Y y) : Amb n) -
      q ((X.per i).siteOf G (X.per (i + 1)) Y x)‖ ≤ δ := by
  have hp (d : Fin 2) (h : y = x + unitStep d) :
      ‖(q ((X.per i).siteOf G (X.per (i + 1)) Y y) : Amb n) -
        q ((X.per i).siteOf G (X.per (i + 1)) Y x)‖ ≤ δ := by
    rw [h, siteOf_step X G i]
    have ht := hδ _ (edge_in_block X G i Y x hx d)
    simpa only [Periods.diff, Periods.tip] using ht
  have hm (d : Fin 2) (h : x = y + unitStep d) :
      ‖(q ((X.per i).siteOf G (X.per (i + 1)) Y y) : Amb n) -
        q ((X.per i).siteOf G (X.per (i + 1)) Y x)‖ ≤ δ := by
    rw [norm_sub_rev, h, siteOf_step X G i]
    have ht := hδ _ (edge_in_block X G i Y y hy d)
    simpa only [Periods.diff, Periods.tip] using ht
  rcases (ObsEdgeLift.stepNorm_eq_one _).mp hn with h | h | h | h
  · exact hp 0 (by rw [← h]; abel)
  · apply hm 0
    calc
      x = y - (y - x) := by abel
      _ = y + unitStep 0 := by rw [h, sub_neg_eq_add]
  · exact hp 1 (by rw [← h]; abel)
  · apply hm 1
    calc
      x = y - (y - x) := by abel
      _ = y + unitStep 1 := by rw [h, sub_neg_eq_add]

theorem block_chord_le {A : ℕ → ℝ} (hG : G.IsRegular A)
    (Y : X.Grp (i + 1)) (q : State (n := n) X i) (δ : ℝ) (hn : 0 ≤ δ)
    (he : ∀ e ∈ blockEdges X G i Y, ‖(X.per i).diff q e‖ ≤ δ)
    (x y : G.block) :
    ‖(readBlock X G i q Y x : Amb n) - readBlock X G i q Y y‖ ≤ A 0 * G.side * δ := by
  obtain ⟨k, v, hk, h0, h1, hv, hs⟩ := hG.path y y.property x x.property
  let f (a : ℕ) := (q ((X.per i).siteOf G (X.per (i + 1)) Y (v a)) : Amb n)
  have hf (a : ℕ) (ha : a ≤ k) : ‖f a - f 0‖ ≤ a * δ := by
    induction a with
    | zero => simp
    | succ a ih =>
      have hstep := path_edge_bound X G i Y q δ he (v a) (v (a + 1))
        (hv a (by omega)) (hv (a+1) ha) (hs a (by omega))
      calc
        ‖f (a + 1) - f 0‖ ≤ ‖f (a + 1) - f a‖ + ‖f a - f 0‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ δ + a * δ := add_le_add hstep (ih (by omega))
        _ = (↑(a+1) : ℝ) * δ := by push_cast; ring
  have hfinal := (hf k le_rfl).trans (mul_le_mul_of_nonneg_right hk hn)
  simpa only [f, h0, h1, readBlock] using hfinal

/-- If every bond in a block is short, the mean is on the long-length branch. -/
theorem block_mean_length {A : ℕ → ℝ} (hG : G.IsRegular A)
    (Y : X.Grp (i + 1)) (q : State (n := n) X i) (δ : ℝ) (hn : 0 ≤ δ)
    (he : ∀ e ∈ blockEdges X G i Y, ‖(X.per i).diff q e‖ ≤ δ)
    (hδ : A 0 * G.side * δ ≤ 1 / 4) :
    3 / 4 ≤ ‖liftBlockMean G (readBlock X G i q Y)‖ := by
  classical
  have hne : G.block.Nonempty := by
    by_contra h
    have hm := hG.mass_pos
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hm
    exact (lt_irrefl 0) hm
  obtain ⟨x, hx⟩ := hne
  let a : Amb n := readBlock X G i q Y ⟨x,hx⟩
  have hc : ‖a - liftBlockMean G (readBlock X G i q Y)‖ ≤ 1 / 4 := by
    unfold liftBlockMean
    apply CentreChords.mean_chord_le hG
    intro y hy
    simp only [dite_eq_left hy]
    exact (block_chord_le X G i hG Y q δ hn he ⟨x,hx⟩ ⟨y,hy⟩).trans hδ
  have ha : ‖a‖ = 1 := by simp [a]
  linarith [norm_sub_norm_le a (liftBlockMean G (readBlock X G i q Y))]

end SigmaModel.ResampleCoupled
