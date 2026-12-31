module

public import SigmaModel.Proofs.Gap.RingEntropyStep.Bounds
public import SigmaModel.Proofs.Gap.RingEntropyStep.Windows
public import SigmaModel.Defs.Gap.Annulus
import Mathlib.Tactic.Positivity

/-!
# The central entropy at one radius (towards `GapRingEntropyStep`)

P2:L6048–6052. The pieces are placed on the torus around the rectangle, and the abstract
estimate is applied: the direct interactions, the number of pieces and the independence of each
piece from its read strips give an explicit bound for the entropy in the central annulus.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.GapRingEntropyStep

open Gap Shape

variable {X : Type} [MeasurableSpace X]

/-- The bound for the central entropy at one radius. -/
@[expose] noncomputable def total (C c Cp cp N k lam ε : ℝ) : ℝ :=
  4 * C * rowK c * Real.exp (-rate c * k) * N ^ 2 +
    (8 * N / lam + 16) *
      (6 * blockBound C c N k +
        C * (26 * N * k) *
          (2 * (Real.exp ε - 1) + 2 * (Cp * (2 + N) ^ 2 * Real.exp (-cp * k))))

theorem klDiv_central_le {v : VertexLaw X} {C c Cp cp : ℝ} (h : Increments v C c)
    (hCp : 0 < Cp) (hpar : v.parallel Cp cp) {D : Rectangle v.w} {r k lam N : ℕ}
    (F : Fits D r k lam) (hN : N = D.longest + 2 * r) {S T : v.Sites} (hS : S ⊆ D.sites)
    (hT : Disjoint T (D.expand r).sites) (q : v.Array) {ε : ℝ}
    (hratio : ∀ D' : Rectangle v.w, D'.valid → D'.longest ≤ max (min lam N) (5 * k) →
      D'.longest + 4 * (r / 40) ≤ v.w → ∀ S' : v.Sites, S' ⊆ D'.sites →
        Disjoint (S ∪ T) (D'.expand (r / 40)).sites → ∀ z, |lr (v := v) S' (S ∪ T) z| ≤ ε) :
    klDiv (marginal (v.given (S ∪ T) q) (D.central r)) (marginal v.law (D.central r)) ≤
      ENNReal.ofReal (total C c Cp cp N k lam ε) := by
  set g := shapeOf D r k lam with hg'
  have hg : g.Good := F.good
  set o := D.origin with ho
  have hfit := F.fit
  have hkr := F.k_le
  have hk := F.k_pos
  have hgr : g.r = r := rfl
  set B : g.Index → v.Sites := fun i => (g.blockZ i).image (emb o) with hB
  set Y : g.Index → v.Sites := fun i => (g.ringZ i).image (emb o) with hY
  set U : g.Index → v.Sites := fun i => (g.readZ i).image (emb o) with hU
  set s1 : ℤ := g.rad false with hs1
  set s2 : ℤ := g.rad true with hs2
  have hs1v : s1 = (r : ℤ) / 8 := rfl
  have hs2v : s2 = (r : ℤ) - (r : ℤ) / 8 := rfl
  set Mid : v.Sites := (g.expBox (s2 - 1)).image (emb o) \
    (g.expBox (s1 + k - 1)).image (emb o) with hMid
  have hblk : ∀ i, g.blockZ i ⊆ g.expBox g.r := fun i => (F.piece_subset i).1
  have hrd : ∀ i, g.readZ i ⊆ g.expBox g.r := fun i => (F.piece_subset i).2.1
  have hrg : ∀ i, g.ringZ i ⊆ g.expBox g.r := fun i => (F.piece_subset i).2.2
  have hYB : ∀ i, Y i ⊆ B i := fun i => Finset.image_subset_image (ringZ_subset_blockZ hg i)
  have hBB : ∀ i j, i ≠ j → Disjoint (B i) (B j) := fun i j hij =>
    F.disjoint_image (hblk i) (hblk j) (blockZ_disjoint hg hij)
  have hUB : ∀ i j, Disjoint (U i) (B j) := fun i j =>
    F.disjoint_image (hrd i) (hblk j) (readZ_disjoint_blockZ hg i j)
  have hBP : ∀ i, Disjoint (B i) (S ∪ T) := fun i =>
    F.disjoint_prescribed hS hT (hblk i)
      ((winZ_disjoint_expBox_zero hg i).mono_left (blockZ_subset_winZ hg i))
  have hUP : ∀ i, Disjoint (U i) (S ∪ T) := fun i =>
    F.disjoint_prescribed hS hT (hrd i)
      ((winZ_disjoint_expBox_zero hg i).mono_left (readZ_subset_winZ hg i))
  have himono : ∀ {t t' : ℤ}, t ≤ t' →
      (g.expBox t).image (emb o) ⊆ (g.expBox t').image (emb o) := fun htt =>
    Finset.image_subset_image (Fits.expBox_mono htt)
  have hZ : D.central r ⊆ Mid := by
    unfold Rectangle.central Rectangle.ring
    have e1 : r / 4 + (3 * r / 4 - r / 4) - 1 = 3 * r / 4 - 1 := by omega
    rw [e1, Fits.expand_sites (D := D) (r := r) (k := k) (lam := lam),
      Fits.expand_sites (D := D) (r := r) (k := k) (lam := lam), hMid]
    refine Finset.sdiff_subset_sdiff (himono ?_) (himono ?_)
    · rw [hs2v]; omega
    · rw [hs1v]; omega
  have hMY : Disjoint Mid (Finset.univ.biUnion Y) := by
    rw [Finset.disjoint_biUnion_right]
    intro i _
    rw [Finset.disjoint_left]
    intro z hz hzY
    rw [hMid, Finset.mem_sdiff] at hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hzY
    have h1 := ringZ_subset_ringBox hg i hp
    rw [mem_ringBox] at h1
    cases hρ : Sum.elim (fun s => s.1.1) (fun s => s.1) i <;> rw [hρ] at h1
    · exact hz.2 (Finset.mem_image_of_mem _ h1.1)
    · have hsub : g.expBox (s2 - 1) ⊆ g.expBox g.r :=
        Fits.expBox_mono (by rw [hgr, hs2v]; omega)
      exact h1.2 (F.mem_of_mem_image (hrg i hp) hsub hz.1)
  have hMP : Disjoint Mid (S ∪ T) := by
    have hsub : g.expBox (s2 - 1) \ g.expBox 0 ⊆ g.expBox g.r :=
      Finset.sdiff_subset.trans (Fits.expBox_mono (by rw [hgr, hs2v]; omega))
    refine Disjoint.mono_left ?_ (F.disjoint_prescribed hS hT hsub Finset.sdiff_disjoint)
    intro z hz
    rw [hMid, Finset.mem_sdiff] at hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz.1
    refine Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hp, fun h0 => hz.2 ?_⟩)
    exact himono (by rw [hs1v]; omega) (Finset.mem_image_of_mem _ h0)
  -- ratio estimate on the windows and independence of the strips
  have hwinratio := window_ratio F hN hS hT hratio
  have hYW : ∀ i, Y i ⊆ (g.winZ i).image (emb o) := fun i =>
    Finset.image_subset_image ((ringZ_subset_blockZ hg i).trans (blockZ_subset_winZ hg i))
  have hUW : ∀ i, U i ⊆ (g.winZ i).image (emb o) := fun i =>
    Finset.image_subset_image (readZ_subset_winZ hg i)
  set τ : ℝ := Cp * (2 + N) ^ 2 * Real.exp (-cp * k) with hτ
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  have hmain := klDiv_shielded_le h B Y U hYB hBB hUB (P := S ∪ T) (Mid := Mid)
    (Z := D.central r) hBP hUP hZ hMY hMP q (ε := ε) (fun _ => τ) (fun _ => hτ0)
    (fun i z => hwinratio i _ (Finset.union_subset (hYW i) (hUW i)) z)
    (fun i z => hwinratio i _ (hYW i) z) (fun i => piece_tv hCp hpar F hN i)
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the numerical bound
  have hC := h.C_pos.le
  have hmid := middle_le h F hN Mid (Finset.univ.biUnion Y) hMid
    (fun i => Finset.subset_biUnion_of_mem Y (Finset.mem_univ i))
  have hblock : ∀ i, interaction C c (B i) (Finset.univ \ (B i ∪ U i)) ≤ blockBound C c N k ∧
      ((Y i).card : ℝ) ≤ 26 * N * k := by
    rintro (⟨⟨ρ, axis, high⟩, j⟩ | σ)
    · exact side_le h F hN hg' ρ axis high j _ _ _ rfl rfl rfl
    · exact corner_le h F hN σ _
  have hε : 0 ≤ ε := by
    have i : g.Index := .inr (false, false, false)
    exact (abs_nonneg _).trans (hwinratio i (Y i) (hYW i) q)
  have he1 : 0 ≤ Real.exp ε - 1 := by
    have := Real.add_one_le_exp ε
    linarith
  set each := 6 * blockBound C c N k +
    C * (26 * N * k) * (2 * (Real.exp ε - 1) + 2 * τ) with heach
  have heach0 : 0 ≤ each := by
    have hK0 := rowK_nonneg c
    have hG0 := depthG_nonneg h.c_pos
    rw [heach, blockBound]
    positivity
  have hsum : ∑ i, (6 * interaction C c (B i) (Finset.univ \ (B i ∪ U i)) +
      C * (Y i).card * (2 * (Real.exp ε - 1) + 2 * τ)) ≤ (8 * N / lam + 16) * each := by
    have h1 : ∀ i : g.Index, 6 * interaction C c (B i) (Finset.univ \ (B i ∪ U i)) +
        C * (Y i).card * (2 * (Real.exp ε - 1) + 2 * τ) ≤ each := fun i => by
      refine add_le_add (mul_le_mul_of_nonneg_left (hblock i).1 (by norm_num)) ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hblock i).2 hC)
        (by positivity)
    refine (Finset.sum_le_card_nsmul Finset.univ _ each fun i _ => h1 i).trans ?_
    rw [Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_index_le F hN) heach0
  unfold total
  rw [← hτ, ← heach]
  linarith

end SigmaModel.GapRingEntropyStep
