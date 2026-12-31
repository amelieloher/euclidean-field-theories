module

public import SigmaModel.Statements.Gap.StripParts
import SigmaModel.Proofs.Gap.LocalSum.Proof
import SigmaModel.Proofs.Gap.StripEntropy.Geometry
import SigmaModel.Proofs.Gap.StripEntropy.Count
import SigmaModel.Proofs.Gap.StripEntropy.Depth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# `GapStripEntropy` (`u.gap.strip`, l.gap.cut), P2:L5869–5895

Averaging over depths and offsets: some depth has relative entropy at most `ε t` for both
prescribed laws. The strips are cut into pieces of length `l = K²`. The entropy at a depth `i` and
an offset `a` is bounded in `Depth.lean` by two terms which are small for large `K`, and a sum of
weights of the pieces. The sum is small on average over `(i, a)`, by `GapLocalSum` at the first
sites of the pieces; one offset for all strips is enough.

The trimming `K` is chosen from `b`, `Λ`, `ε` and the constants of the family, then the radius `h`
of the local sum, then the threshold `t₀`.
-/

namespace SigmaModel.GapStripEntropy

open Gap GapStripDensity Filter
open scoped Topology

/-- The choice of the trimming `K`, P2:L5891–5895. -/
private theorem exists_trim {c c' C' ε : ℝ} (hc : 0 < c) (hc' : 0 < c') (hε : 0 < ε)
    (C : ℝ) (b Λ : ℕ) :
    ∃ K : ℕ, b ≤ K ∧ 1 ≤ K ∧ 16 * C' * Λ / K ≤ ε / 8 ∧
      16 * C' * Λ * Real.exp (-c' * K) ≤ ε / 8 ∧
      16 * b * Λ * C * (C * (2 + ((K ^ 2 + b + 4 * K : ℕ) : ℝ)) ^ 2 * Real.exp (-c * K)) ≤
        ε / 8 := by
  have h8 : (0 : ℝ) < ε / 8 := by positivity
  have h₁ : ∀ᶠ K : ℕ in atTop, 16 * C' * Λ / (K : ℝ) ≤ ε / 8 :=
    (tendsto_const_div_atTop_nhds_zero_nat _).eventually_le_const h8
  have hexp (s d : ℝ) (hd : 0 < d) (A : ℝ) :
      ∀ᶠ K : ℕ in atTop, A * ((K : ℝ) ^ s * Real.exp (-d * K)) ≤ ε / 8 := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s d hd).comp
      tendsto_natCast_atTop_atTop).const_mul A
    rw [mul_zero] at h
    exact h.eventually_le_const h8
  have h₂ := hexp 0 c' hc' (16 * C' * Λ)
  have h₃ := hexp 4 c hc (16 * b * Λ * C ^ 2 * (7 + b) ^ 2)
  obtain ⟨K, ⟨⟨k₁, k₂⟩, k₃⟩, k₄⟩ :=
    (((h₁.and h₂).and h₃).and (eventually_ge_atTop (max b 1))).exists
  have hbK : b ≤ K := (le_max_left _ _).trans k₄
  have hK : 1 ≤ K := (le_max_right _ _).trans k₄
  rw [Real.rpow_zero, one_mul] at k₂
  refine ⟨K, hbK, hK, k₁, k₂, le_trans ?_ k₃⟩
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hL : 2 + ((K ^ 2 + b + 4 * K : ℕ) : ℝ) ≤ (7 + b) * (K : ℝ) ^ 2 := by
    have hsq : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith only [hK']
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have hbsq : (b : ℝ) * 1 ≤ b * (K : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (hK'.trans hsq) hb0
    push_cast
    nlinarith only [hK', hsq, hbsq]
  have h4 : (K : ℝ) ^ (4 : ℝ) = ((K : ℝ) ^ 2) ^ 2 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
  have hsq := pow_le_pow_left₀ (by positivity) hL 2
  calc 16 * b * Λ * C * (C * (2 + ((K ^ 2 + b + 4 * K : ℕ) : ℝ)) ^ 2 * Real.exp (-c * K))
      = 16 * b * Λ * C ^ 2 * ((2 + ((K ^ 2 + b + 4 * K : ℕ) : ℝ)) ^ 2 * Real.exp (-c * K)) := by
        ring
    _ ≤ 16 * b * Λ * C ^ 2 * (((7 + b) * (K : ℝ) ^ 2) ^ 2 * Real.exp (-c * K)) := by
        gcongr
    _ = 16 * b * Λ * C ^ 2 * (7 + b) ^ 2 * ((K : ℝ) ^ (4 : ℝ) * Real.exp (-c * K)) := by
        rw [h4]
        ring

private theorem mem_ball_self {R : ℕ} (x : Site R R) (r : ℕ) : x ∈ Compact.ball x r := by
  simp only [Compact.ball, square, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]
  exact ⟨r, r, ⟨by omega, by omega⟩, sub_add_cancel _ _⟩

/-- The sum of the weights over all depths, offsets and pieces of a family of strips, by the local
errors at the first sites of the pieces, P2:L5877–5884. -/
private theorem sum_weight_le {X : Type} [MeasurableSpace X] {v : VertexLaw X} {C c : ℝ}
    (hC : 0 < C) (hinc : v.increments C c) {O Z : v.Sites} {K b M Λ t T : ℕ}
    {R : ℕ → Fin M → Rectangle v.w} {axis : Fin M → Bool} {V : ℕ → v.Sites}
    (hfam : StripFamily O K b M Λ t T R axis V Z) (h l u m : ℕ) (hh : Λ * h ≤ t)
    (hu : l + b + 4 * K ≤ u) (P P' : v.Sites) (q q' : v.Array) {E₀ : ℝ}
    (hE₀ : ∑ y ∈ Z.filter (fun x => Compact.ball x h ⊆ Z),
      (2 * dev v P q (Compact.neighbourhood {y} u) +
        dev v P' q' (Compact.neighbourhood {y} u)) ≤ E₀) :
    ∑ i ∈ Finset.range T, ∑ a ∈ Finset.range l, ∑ σ, ∑ p ∈ Finset.range m,
        weight v C P P' q q' (R i σ) (axis σ) l a p K ≤
      M * (2 * C * (b * l) * E₀) + T * l * M * ((2 * h + 1 : ℕ) * (2 * C * (b * l) * 3)) := by
  set E := fun y : Site v.w v.w => 2 * dev v P q (Compact.neighbourhood {y} u) +
    dev v P' q' (Compact.neighbourhood {y} u) with hE
  have hE0 : ∀ y, 0 ≤ E y := fun y =>
    add_nonneg (mul_nonneg zero_le_two (dev_nonneg _ _ _)) (dev_nonneg _ _ _)
  have hlen : ∀ i < T, ∀ σ, (R i σ).axisLength (!axis σ) ≤ v.w := fun i hi σ =>
    length_le_period (hfam.system i hi) σ
  have hcard : ∀ i < T, ∀ σ a p, (((R i σ).piece (axis σ) l a p).sites.card : ℝ) ≤ b * l := by
    intro i hi σ a p
    exact_mod_cast (card_piece_le _ _ _ _ _ _ ((hfam.system i hi).valid σ).2.1).trans
      (Nat.mul_le_mul_left b (card_pieceRange_le _ _ _ _))
  refine (sum_pieces_le T l m M h (fun i σ => (R i σ).axisLength (!axis σ))
    (fun i σ s => point (R i σ).origin (axis σ) 0 s) E
    (Z.filter fun x => Compact.ball x h ⊆ Z)
    (fun i σ a p => weight v C P P' q q' (R i σ) (axis σ) l a p K) (2 * C * (b * l))
    (2 * C * (b * l) * 3) hE0 (by positivity) (by positivity) ?_ ?_ ?_ ?_ ?_).trans
    (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE₀ (by positivity))
      (Nat.cast_nonneg M)) le_rfl)
  · intro σ i hi i' hi' s hs s' hs' heq
    have h₁ := point_mem_row (R i σ) (axis σ) s hs
    have h₂ := point_mem_row (R i' σ) (axis σ) s' hs'
    have hii : i = i' := by
      by_contra hne
      rw [heq] at h₁
      exact Finset.disjoint_left.mp (hfam.rows i hi i' hi' hne σ) h₁ h₂
    subst hii
    exact ⟨rfl, point_row_injective _ _ (hs.trans_le (hlen i hi σ))
      (hs'.trans_le (hlen i hi σ)) heq⟩
  · intro i hi σ s hs hs'
    have hball := hfam.inner h hh i hi σ _ (point_mem_inner (R i σ) (axis σ) s h hs hs')
    exact Finset.mem_filter.mpr ⟨hball (mem_ball_self _ _), hball⟩
  · intro i hi σ a _ p hp
    have h₁ : pieceRange l a p ((R i σ).axisLength (!axis σ)) = ∅ :=
      Finset.Ico_eq_empty (by omega)
    have h₂ := card_piece_le (R i σ) (axis σ) l a p b ((hfam.system i hi).valid σ).2.1
    rw [h₁, Finset.card_empty, mul_zero, Nat.le_zero] at h₂
    simp only [weight, h₂, Nat.cast_zero, mul_zero, zero_mul]
  · intro i hi σ a _ p _
    have hsub : ((R i σ).piece (axis σ) l a p).sites ∪
        ((R i σ).piece (axis σ) l a p).outerStrips (axis σ) K ⊆
        Compact.neighbourhood {point (R i σ).origin (axis σ) 0 (p * l - a : ℕ)} u := by
      refine (piece_subset_neighbourhood (R i σ) (axis σ) l a p K b
        ((hfam.system i hi).valid σ).2.1).trans fun x hx => ?_
      simp only [Compact.neighbourhood, Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.imp fun y hy => ⟨hy.1, hy.2.trans hu⟩⟩
    refine mul_le_mul (mul_le_mul_of_nonneg_left (hcard i hi σ a p) (by positivity))
      (add_le_add (mul_le_mul_of_nonneg_left (dev_mono hinc P q hsub) zero_le_two)
        (dev_mono hinc P' q' hsub)) ?_ (by positivity)
    exact add_nonneg (mul_nonneg zero_le_two (dev_nonneg _ _ _)) (dev_nonneg _ _ _)
  · intro i hi σ a _ p
    refine mul_le_mul (mul_le_mul_of_nonneg_left (hcard i hi σ a p) (by positivity))
      ?_ ?_ (by positivity)
    · refine (add_le_add (mul_le_mul_of_nonneg_left (dev_le_one hinc P q _) zero_le_two)
        (dev_le_one hinc P' q' _)).trans (by norm_num)
    · exact add_nonneg (mul_nonneg zero_le_two (dev_nonneg _ _ _)) (dev_nonneg _ _ _)

end SigmaModel.GapStripEntropy

public section

namespace SigmaModel

open Gap GapStripEntropy MeasureTheory

/-- Averaging over depths and offsets: some depth has relative entropy at most `ε t` for both
prescribed laws. P2:L5869–5895. -/
theorem GapStripEntropy.proof : GapStripEntropy.Stmt := by
  intro X _ _ F hreg hsel b Λ hb hΛ ε hε
  have hreg' := hreg
  obtain ⟨C, c, hC, hc, hF⟩ := hreg'
  obtain ⟨C', c', hC', hc', hdepth⟩ := exists_depth_bound C c hC hc
  -- the trimming, the length of the pieces and the radius of the local sum
  obtain ⟨K, hbK, hK, k₁, k₂, k₃⟩ := exists_trim (c := c) (C' := C') hc hc' hε C b Λ
  have hl0 : 0 < K ^ 2 := by positivity
  set u : ℕ := K ^ 2 + b + 4 * K with hu
  set ε' : ℝ := ε / (384 * C * b * Λ ^ 2) with hε'
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hΛ0 : (0 : ℝ) < Λ := by exact_mod_cast hΛ
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨h, -, hloc⟩ := GapLocalSum.proof X F hreg hsel u ε' hε'0
  set const : ℝ := 2 * C' * (Λ * K + 16 * K) + 48 * (2 * h + 1) * C * b * (K ^ 2 : ℕ)
    with hconst
  refine ⟨K, max (Λ * h) (max (2 * h) (max u (max 1 ⌈8 * const / ε⌉₊))), hbK, ?_⟩
  intro j
  dsimp only
  intro t T M ht htw htT hM P P' R axis V Z hfam q q'
  simp only [max_le_iff] at ht
  obtain ⟨htΛ, hth, htu, ht1, htc⟩ := ht
  obtain ⟨h3, hinc, hpar⟩ := hF j
  have hT : 0 < T := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at htT
    omega
  -- the local errors at the first sites of the pieces
  have hE : ∑ y ∈ Z.filter (fun x => Compact.ball x h ⊆ Z),
      (2 * dev (F j) P q (Compact.neighbourhood {y} u) +
        dev (F j) P' q' (Compact.neighbourhood {y} u)) ≤ 3 * ε' * (Λ * t ^ 2) := by
    have h2h : 2 * h ≤ (F j).w := hth.trans htw
    have h₁ : ∑ y ∈ Z.filter (fun x => Compact.ball x h ⊆ Z),
        dev (F j) P q (Compact.neighbourhood {y} u) ≤ ε' * Z.card :=
      hloc j h2h Z P (hfam.free.mono_right Finset.subset_union_left) q
    have h₂ : ∑ y ∈ Z.filter (fun x => Compact.ball x h ⊆ Z),
        dev (F j) P' q' (Compact.neighbourhood {y} u) ≤ ε' * Z.card :=
      hloc j h2h Z P' (hfam.free.mono_right Finset.subset_union_right) q'
    have harea : (Z.card : ℝ) ≤ Λ * t ^ 2 := by exact_mod_cast hfam.area
    have h₃ := mul_le_mul_of_nonneg_left harea hε'0.le
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have htotal := sum_weight_le hC hinc hfam h (K ^ 2) u (Λ * t / K ^ 2 + 2) htΛ le_rfl
    P P' q q' hE
  -- some depth and offset is at most the average
  set G : ℝ := ε * t / 8 + 48 * (2 * h + 1) * C * b * (K ^ 2 : ℕ) with hG
  have hmean : ∑ x ∈ Finset.range T ×ˢ Finset.range (K ^ 2),
        ∑ σ, ∑ p ∈ Finset.range (Λ * t / K ^ 2 + 2),
          weight (F j) C P P' q q' (R x.1 σ) (axis σ) (K ^ 2) x.2 p K ≤
      ∑ _x ∈ Finset.range T ×ˢ Finset.range (K ^ 2), G := by
    rw [Finset.sum_product, Finset.sum_const, Finset.card_product, Finset.card_range,
      Finset.card_range, nsmul_eq_mul, Nat.cast_mul]
    refine htotal.trans ?_
    set l : ℕ := K ^ 2
    have hM' : (M : ℝ) ≤ 8 := by exact_mod_cast hM
    have htT' : (t : ℝ) ≤ Λ * T := by exact_mod_cast htT
    have h₁ : (M : ℝ) * (2 * C * (b * l) * (3 * ε' * (Λ * t ^ 2))) ≤ T * l * (ε * t / 8) := by
      calc (M : ℝ) * (2 * C * (b * l) * (3 * ε' * (Λ * t ^ 2)))
          ≤ 8 * (2 * C * (b * l) * (3 * ε' * (Λ * t ^ 2))) := by gcongr
        _ = 48 * C * b * l * ε' * t * Λ * t := by ring
        _ ≤ 48 * C * b * l * ε' * t * Λ * (Λ * T) :=
            mul_le_mul_of_nonneg_left htT' (by positivity)
        _ = T * l * (ε * t / 8) := by
            rw [hε']
            field_simp
            ring
    have h₂ : (T : ℝ) * l * M * (((2 * h + 1 : ℕ) : ℝ) * (2 * C * (b * l) * 3)) ≤
        T * l * (48 * (2 * h + 1) * C * b * l) := by
      calc (T : ℝ) * l * M * (((2 * h + 1 : ℕ) : ℝ) * (2 * C * (b * l) * 3))
          ≤ T * l * 8 * (((2 * h + 1 : ℕ) : ℝ) * (2 * C * (b * l) * 3)) := by gcongr
        _ = T * l * (48 * (2 * h + 1) * C * b * l) := by
            push_cast
            ring
    rw [hG, mul_add]
    exact add_le_add h₁ h₂
  obtain ⟨⟨i, a⟩, hia, hgood⟩ := Finset.exists_le_of_sum_le
    ((Finset.nonempty_range_iff.mpr hT.ne').product (Finset.nonempty_range_iff.mpr hl0.ne')) hmean
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hia
  have hent := hdepth X (F j) h3 hinc hpar K b M Λ t (R i) axis (V i) P P' hb hbK hM
    (hfam.system i hia.1) (hfam.corner i hia.1) (hfam.length i hia.1) (htu.trans htw) a hia.2 q q'
  refine ⟨i, hia.1, hent.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  -- the sum of the bounds
  have htR : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hbig : 8 * const ≤ ε * t := by
    have h₁ : 8 * const / ε ≤ t := Nat.ceil_le.mp htc
    rw [div_le_iff₀ hε] at h₁
    linarith
  have e₁ := mul_le_mul_of_nonneg_right k₁ htR
  have e₂ := mul_le_mul_of_nonneg_right k₂ htR
  have e₃ := mul_le_mul_of_nonneg_right k₃ htR
  rw [← hu]
  have herr : 2 * (C' * (Λ * K + 8 * Λ * t / K + 16 * K + Real.exp (-c' * K) * (8 * Λ * t))) =
      2 * C' * (Λ * K + 16 * K) + 16 * C' * Λ / K * t +
        16 * C' * Λ * Real.exp (-c' * K) * t := by
    ring
  have hpos : 0 ≤ ε * t := mul_nonneg hε.le htR
  dsimp only at hgood
  rw [hconst] at hbig
  rw [hG] at hgood
  linarith

end SigmaModel
