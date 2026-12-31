module

public import SigmaModel.Proofs.Gap.RingEntropyStep.Torus
public import SigmaModel.Proofs.Gap.RingEntropyStep.Abstract
import SigmaModel.Proofs.Gap.CutDensity.InteractionSums
import Mathlib.Tactic.Positivity

/-!
# Interactions and counts of the pieces (towards `GapRingEntropyStep`)

P2:L5970–5973 and L6048–6052. The direct interaction of the middle region and of every free
block with the sites it does not see, and the number of pieces.
-/

public section

namespace SigmaModel.GapRingEntropyStep

open Gap Shape

variable {X : Type} [MeasurableSpace X] {v : VertexLaw X} {C c : ℝ}

/-- The uniform exponential rate used for the lattice sums. -/
@[expose] noncomputable def rate (c : ℝ) : ℝ := min (c / 2) (1 / 2)

theorem rate_pos {c : ℝ} (hc : 0 < c) : 0 < rate c := lt_min (by linarith) (by norm_num)

theorem rate_lt_one (c : ℝ) : rate c < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)

theorem two_mul_rate_le (c : ℝ) : 2 * rate c ≤ c := by
  have := min_le_left (c / 2) (1 / 2 : ℝ)
  unfold rate
  linarith

/-- The constant of the two-dimensional lattice sum. -/
@[expose] noncomputable def rowK (c : ℝ) : ℝ := (4 / rate c) ^ 2

/-- The constant of the one-dimensional depth sum. -/
@[expose] noncomputable def depthG (c : ℝ) : ℝ := 2 / (1 - Real.exp (-rate c))

theorem rowK_nonneg (c : ℝ) : 0 ≤ rowK c := sq_nonneg _

theorem depthG_nonneg {c : ℝ} (hc : 0 < c) : 0 ≤ depthG c := by
  have : Real.exp (-rate c) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith [rate_pos hc])
  exact div_nonneg (by norm_num) (by linarith)

theorem interaction_le_sum (h : Increments v C c) (A T : v.Sites) (f : Site v.w v.w → ℝ)
    (hf : ∀ x ∈ A, ∑ y ∈ T, Real.exp (-c * siteDist x y) ≤ f x) :
    interaction C c A T ≤ C * ∑ x ∈ A, f x :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum hf) h.C_pos.le

/-- The middle region is at distance `k` from everything outside the two rings. -/
theorem middle_le (h : Increments v C c) {D : Rectangle v.w} {r k lam N : ℕ}
    (F : Fits D r k lam) (hN : N = D.longest + 2 * r) (Mid Y : v.Sites)
    (hMid : Mid =
      ((shapeOf D r k lam).expBox ((shapeOf D r k lam).rad true - 1)).image (emb D.origin) \
        ((shapeOf D r k lam).expBox ((shapeOf D r k lam).rad false + k - 1)).image
          (emb D.origin))
    (hY : ∀ i, ((shapeOf D r k lam).ringZ i).image (emb D.origin) ⊆ Y) :
    interaction C c Mid (Finset.univ \ (Mid ∪ Y)) ≤
      2 * C * rowK c * Real.exp (-rate c * k) * (N : ℝ) ^ 2 := by
  set g := shapeOf D r k lam with hg'
  have hg : g.Good := F.good
  set o := D.origin with ho
  set e := Real.exp (-rate c * k) with he
  have he0 : 0 < e := Real.exp_pos _
  have hK0 := rowK_nonneg c
  have hgk : g.k = k := rfl
  have hgr : g.r = r := rfl
  have hfit := F.fit
  have hkr := F.k_le
  have hk := F.k_pos
  set s1 : ℤ := g.rad false with hs1
  set s2 : ℤ := g.rad true with hs2
  have hs1v : s1 = (r : ℤ) / 8 := rfl
  have hs2v : s2 = (r : ℤ) - (r : ℤ) / 8 := rfl
  have hrow : ∀ x ∈ Mid, ∑ y ∈ Finset.univ \ (Mid ∪ Y),
      Real.exp (-c * siteDist x y) ≤ (e + e) * rowK c := by
    intro x hx
    refine GapPieceInteraction.exp_row_le_of_dist_or (rate_pos h.c_pos) (rate_lt_one c)
      (two_mul_rate_le c) x _ k k fun y hy => ?_
    refine Or.inl ?_
    by_contra hlt
    rw [hMid, Finset.mem_sdiff] at hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx.1
    obtain ⟨p', rfl, hp'⟩ := exists_near o p y (not_le.mp hlt)
    have hp1 : p ∉ g.expBox (s1 + k - 1) := fun hh => hx.2 (Finset.mem_image_of_mem _ hh)
    rw [mem_expBox] at hp hp1
    have h2 : p' ∈ g.expBox (s2 + k - 1) := by
      rw [mem_expBox]
      omega
    have h1 : p' ∉ g.expBox (s1 - 1) := by
      rw [mem_expBox]
      omega
    have hsub : ∀ t : ℤ, t ≤ s2 + k - 1 → g.expBox t ⊆ g.expBox g.r := fun t ht =>
      Fits.expBox_mono (by rw [hgr]; omega)
    rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hy
    have hring : ∀ ρ, p' ∈ g.ringBox ρ → False := by
      intro ρ hρ
      obtain ⟨i, hi⟩ := exists_ringZ hg ρ hρ
      exact hy.2.2 (hY i (Finset.mem_image_of_mem _ hi))
    by_cases h3 : p' ∈ g.expBox (s1 + k - 1)
    · exact hring false (mem_ringBox.mpr ⟨by rwa [← hs1, hgk], by rwa [← hs1]⟩)
    by_cases h4 : p' ∈ g.expBox (s2 - 1)
    · refine hy.2.1 ?_
      rw [hMid, Finset.mem_sdiff]
      exact ⟨Finset.mem_image_of_mem _ h4, fun hh => h3
        (F.mem_of_mem_image (hsub _ le_rfl h2) (hsub _ (by rw [hs1v, hs2v]; omega)) hh)⟩
    · exact hring true (mem_ringBox.mpr ⟨by rwa [← hs2, hgk], by rwa [← hs2]⟩)
  have hcard : (Mid.card : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h1 : Mid ⊆ (D.expand r).sites := by
      rw [Fits.expand_sites (D := D) (r := r) (k := k) (lam := lam) r, hMid]
      refine Finset.sdiff_subset.trans
        (Finset.image_subset_image (Fits.expBox_mono ?_))
      omega
    have h2 : (D.expand r).sites.card ≤ (D.width + 2 * r) * (D.height + 2 * r) := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_range, Finset.card_range]
      exact le_rfl
    have hW : D.width ≤ D.longest := le_max_left _ _
    have hH : D.height ≤ D.longest := le_max_right _ _
    have h3 : Mid.card ≤ N * N :=
      (Finset.card_le_card h1).trans (h2.trans (Nat.mul_le_mul (by omega) (by omega)))
    rw [sq]
    exact_mod_cast h3
  refine (interaction_le_sum h _ _ (fun _ => (e + e) * rowK c) hrow).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_right hcard (show 0 ≤ (e + e) * rowK c by positivity)
  exact (mul_le_mul_of_nonneg_left h1 h.C_pos.le).trans_eq (by ring)

/-- The bound for the interaction of one free block. -/
@[expose] noncomputable def blockBound (C c N k : ℝ) : ℝ :=
  C * rowK c * (3 * k * (depthG c + N * Real.exp (-rate c * k)) + 50 * k ^ 2)

/-- The interaction and size of a corner piece. -/
theorem corner_le (h : Increments v C c) {D : Rectangle v.w} {r k lam N : ℕ}
    (F : Fits D r k lam) (hN : N = D.longest + 2 * r) (σ : Bool × Bool × Bool) (T : v.Sites) :
    interaction C c (((shapeOf D r k lam).blockZ (.inr σ)).image (emb D.origin)) T ≤
        blockBound C c N k ∧
      ((((shapeOf D r k lam).ringZ (.inr σ)).image (emb D.origin)).card : ℝ) ≤ 26 * N * k := by
  set g := shapeOf D r k lam with hg'
  have hg : g.Good := F.good
  have hgk : g.k = k := rfl
  have hfit := F.fit
  have hkr := F.k_le
  have hK0 := rowK_nonneg c
  have hG0 := depthG_nonneg h.c_pos
  have hC := h.C_pos.le
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hkN : (k : ℝ) ≤ N := by exact_mod_cast (show k ≤ N by omega)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hcard : (g.blockZ (.inr σ)).card = (5 * k) * (5 * k) := by
    simp only [Shape.blockZ, box, Finset.card_product, Int.card_Ico, hgk]
    congr 1 <;> omega
  have hrow : ∀ p ∈ g.blockZ (.inr σ), ∑ y ∈ T,
      Real.exp (-c * siteDist (emb D.origin p) y) ≤ (1 + 1) * rowK c := by
    intro p _
    have := GapPieceInteraction.exp_row_le_of_dist_or (rate_pos h.c_pos) (rate_lt_one c)
      (two_mul_rate_le c) (emb D.origin p) T 0 0 (fun y _ => Or.inl (Nat.zero_le _))
    simpa [rowK] using this
  constructor
  · refine (interaction_le_sum h _ _ (fun x => ∑ y ∈ T, Real.exp (-c * siteDist x y))
      fun x _ => le_rfl).trans ?_
    refine (mul_le_mul_of_nonneg_left ((Finset.sum_image_le_of_nonneg fun x _ =>
      Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (Finset.sum_le_sum hrow)) hC).trans ?_
    rw [Finset.sum_const, hcard, nsmul_eq_mul, blockBound]
    have h0 : 0 ≤ C * rowK c * (3 * (k : ℝ) * (depthG c + N * Real.exp (-rate c * k))) := by
      positivity
    push_cast
    nlinarith [h0]
  · have h1 : ((g.ringZ (.inr σ)).image (emb D.origin)).card ≤ (5 * k) * (5 * k) := by
      refine Finset.card_image_le.trans (hcard ▸ Finset.card_le_card ?_)
      exact ringZ_subset_blockZ hg _
    have h2 : (((g.ringZ (.inr σ)).image (emb D.origin)).card : ℝ) ≤ (5 * k) * (5 * k) := by
      exact_mod_cast h1
    have h3 := mul_le_mul_of_nonneg_right hkN hk0
    have h4 := mul_nonneg hN0 hk0
    nlinarith

/-- The interaction and size of a side piece. -/
theorem side_le (h : Increments v C c) {D : Rectangle v.w} {r k lam N : ℕ}
    (F : Fits D r k lam) (hN : N = D.longest + 2 * r) {g : Shape}
    (hg' : g = shapeOf D r k lam) (ρ axis high : Bool) (j : Fin (g.count ρ axis))
    (B Y U : v.Sites)
    (hB : B = (g.blockZ (.inl ⟨(ρ, axis, high), j⟩)).image (emb D.origin))
    (hY : Y = (g.ringZ (.inl ⟨(ρ, axis, high), j⟩)).image (emb D.origin))
    (hU : U = (g.readZ (.inl ⟨(ρ, axis, high), j⟩)).image (emb D.origin)) :
    interaction C c B (Finset.univ \ (B ∪ U)) ≤ blockBound C c N k ∧
      (Y.card : ℝ) ≤ 26 * N * k := by
  have hg : g.Good := hg' ▸ F.good
  set o := D.origin with ho
  have hgk : g.k = k := by rw [hg']; rfl
  have hfit := F.fit
  have hkr := F.k_le
  have hk := F.k_pos
  have hK0 := rowK_nonneg c
  have hG0 := depthG_nonneg h.c_pos
  have hC := h.C_pos.le
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  set a := rate c with ha
  have ha0 : 0 < a := rate_pos h.c_pos
  set e := Real.exp (-a * k) with he
  have he0 : 0 < e := Real.exp_pos _
  have hs := side_bounds hg ρ axis j
  set t0 := g.a0 ρ j with ht0
  set t1 := g.a1 ρ axis j with ht1
  set n := (t1 - t0).toNat with hn
  set m := g.n0 ρ axis high with hm
  have hnN : n ≤ N := by
    have hW : D.width ≤ D.longest := le_max_left _ _
    have hH : D.height ≤ D.longest := le_max_right _ _
    have h1 : g.thi ρ axis - g.tlo ρ ≤ N := by
      rw [hg']
      cases ρ <;> cases axis <;>
        simp only [Shape.thi, Shape.tlo, Shape.rad, shapeOf, Bool.cond_true,
          Bool.cond_false] <;> omega
    omega
  have hnR : (n : ℝ) ≤ N := by exact_mod_cast hnN
  set tang : ℤ × ℤ → ℤ := fun p => bif axis then p.1 else p.2 with htang
  set dep : ℤ × ℤ → ℕ := fun p => (min (tang p - t0) (t1 - 1 - tang p)).toNat with hdep
  have hrow : ∀ p ∈ g.blockZ (.inl ⟨(ρ, axis, high), j⟩), ∑ y ∈ Finset.univ \ (B ∪ U),
      Real.exp (-c * siteDist (emb o p) y) ≤ (Real.exp (-a * dep p) + e) * rowK c := by
    intro p hp
    refine GapPieceInteraction.exp_row_le_of_dist_or ha0 (rate_lt_one c)
      (two_mul_rate_le c) _ _ (dep p) k fun y hy => ?_
    by_contra hlt
    rw [not_or, not_le, not_le] at hlt
    obtain ⟨p', rfl, hp'⟩ := exists_near o p y (lt_min hlt.1 hlt.2)
    have hp'W : p' ∈ g.blockZ (.inl ⟨(ρ, axis, high), j⟩) ∨
        p' ∈ g.readZ (.inl ⟨(ρ, axis, high), j⟩) := by
      simp only [Shape.blockZ, Shape.readZ, Finset.mem_union, mem_sbox] at hp ⊢
      rw [← ht0, ← ht1, ← hm, hgk] at hp ⊢
      simp only [hdep, htang] at hp'
      cases axis <;> simp only [Bool.cond_true, Bool.cond_false] at hp hp' ⊢ <;> omega
    rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hy
    rcases hp'W with hp'W | hp'W
    · exact hy.2.1 (hB ▸ Finset.mem_image_of_mem _ hp'W)
    · exact hy.2.2 (hU ▸ Finset.mem_image_of_mem _ hp'W)
  -- the sum of the depth weights over the block
  have hsum : ∑ p ∈ g.blockZ (.inl ⟨(ρ, axis, high), j⟩),
      (Real.exp (-a * dep p) + e) * rowK c ≤
      (3 * k : ℕ) * (depthG c + N * e) * rowK c := by
    have hmap : g.blockZ (.inl ⟨(ρ, axis, high), j⟩) ⊆
        (Finset.range n ×ˢ Finset.range (3 * k)).image
          (fun z : ℕ × ℕ => bif axis then (t0 + z.1, m - k + z.2)
            else (m - k + z.2, t0 + z.1)) := by
      intro p hp
      simp only [Shape.blockZ, mem_sbox] at hp
      rw [← ht0, ← ht1, ← hm, hgk] at hp
      rw [Finset.mem_image]
      refine ⟨((tang p - t0).toNat, ((bif axis then p.2 else p.1) - (m - k)).toNat), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        simp only [htang]
        cases axis <;> simp only [Bool.cond_true, Bool.cond_false] at hp ⊢ <;> omega
      · simp only [htang]
        cases axis <;> simp only [Bool.cond_true, Bool.cond_false] at hp ⊢ <;>
          exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hmap fun _ _ _ => by positivity).trans ?_
    refine (Finset.sum_image_le_of_nonneg fun _ _ => by positivity).trans ?_
    rw [Finset.sum_product]
    have hinner : ∀ u ∈ Finset.range n, (∑ z ∈ Finset.range (3 * k),
        (Real.exp (-a * dep (bif axis then (t0 + u, m - k + z)
          else (m - k + z, t0 + u))) + e) * rowK c) =
          (3 * k : ℕ) * ((Real.exp (-a * (min u (n - 1 - u) : ℕ)) + e) * rowK c) := by
      intro u hu
      rw [Finset.mem_range] at hu
      have hd : ∀ z : ℕ, dep (bif axis then (t0 + u, m - k + z)
          else (m - k + z, t0 + u)) = min u (n - 1 - u) := by
        intro z
        simp only [hdep, htang]
        cases axis <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
      simp only [hd, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (add_le_add (GapPieceInteraction.sum_exp_depth_le ha0 n)
        (mul_le_mul_of_nonneg_right hnR he0.le)) hK0) (Nat.cast_nonneg _)
  constructor
  · refine (interaction_le_sum h _ _ (fun x => ∑ y ∈ Finset.univ \ (B ∪ U),
      Real.exp (-c * siteDist x y)) fun x _ => le_rfl).trans ?_
    have h1 : ∑ x ∈ B, ∑ y ∈ Finset.univ \ (B ∪ U), Real.exp (-c * siteDist x y) ≤
        ∑ p ∈ g.blockZ (.inl ⟨(ρ, axis, high), j⟩),
          ∑ y ∈ Finset.univ \ (B ∪ U), Real.exp (-c * siteDist (emb o p) y) := by
      conv_lhs => arg 1; rw [hB]
      exact Finset.sum_image_le_of_nonneg fun x _ =>
        Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    refine (mul_le_mul_of_nonneg_left (h1.trans ((Finset.sum_le_sum hrow).trans hsum))
      hC).trans ?_
    rw [blockBound, ← ha, ← he]
    have h0 : 0 ≤ C * rowK c * (50 * (k : ℝ) ^ 2) := by positivity
    push_cast
    nlinarith [h0]
  · have hsub : g.ringZ (.inl ⟨(ρ, axis, high), j⟩) ⊆
        (Finset.range n ×ˢ Finset.range k).image
          (fun z : ℕ × ℕ => bif axis then (t0 + z.1, m + z.2) else (m + z.2, t0 + z.1)) := by
      intro p hp
      simp only [Shape.ringZ, mem_sbox] at hp
      rw [← ht0, ← ht1, ← hm, hgk] at hp
      rw [Finset.mem_image]
      refine ⟨((tang p - t0).toNat, ((bif axis then p.2 else p.1) - m).toNat), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        simp only [htang]
        cases axis <;> simp only [Bool.cond_true, Bool.cond_false] at hp ⊢ <;> omega
      · simp only [htang]
        cases axis <;> simp only [Bool.cond_true, Bool.cond_false] at hp ⊢ <;>
          exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    have h1 : Y.card ≤ n * k := by
      rw [hY]
      refine Finset.card_image_le.trans ((Finset.card_le_card hsub).trans
        (Finset.card_image_le.trans ?_))
      rw [Finset.card_product, Finset.card_range, Finset.card_range]
    have h2 : (Y.card : ℝ) ≤ n * k := by exact_mod_cast h1
    have h3 := mul_le_mul_of_nonneg_right hnR hk0
    have h4 := mul_nonneg hN0 hk0
    linarith

/-- The number of pieces. -/
theorem card_index_le {w : ℕ} {D : Rectangle w} {r k lam N : ℕ} (F : Fits D r k lam)
    (hN : N = D.longest + 2 * r) :
    (Fintype.card (shapeOf D r k lam).Index : ℝ) ≤ 8 * N / lam + 16 := by
  set g := shapeOf D r k lam with hg'
  have hkr := F.k_le
  have hk := F.k_pos
  have hlam := F.lam_pos
  have hcount : ∀ ρ axis, (g.count ρ axis : ℝ) ≤ (N : ℝ) / lam + 1 := by
    intro ρ axis
    have hW : D.width ≤ D.longest := le_max_left _ _
    have hH : D.height ≤ D.longest := le_max_right _ _
    have h1 : (g.thi ρ axis - g.tlo ρ).toNat ≤ N := by
      have : g.thi ρ axis - g.tlo ρ ≤ N := by
        cases ρ <;> cases axis <;>
          simp only [hg', Shape.thi, Shape.tlo, Shape.rad, shapeOf, Bool.cond_true,
            Bool.cond_false] <;> omega
      omega
    have h2 : g.count ρ axis * lam ≤ N + lam := by
      have h3 := Nat.div_mul_le_self ((g.thi ρ axis - g.tlo ρ).toNat + lam - 1) lam
      change (((g.thi ρ axis - g.tlo ρ).toNat + lam - 1) / lam) * lam ≤ N + lam
      omega
    have hl : (0 : ℝ) < lam := by exact_mod_cast hlam
    rw [div_add_one hl.ne', le_div_iff₀ hl]
    exact_mod_cast h2
  have h1 : Fintype.card g.Index = (∑ σ : Bool × Bool × Bool, g.count σ.1 σ.2.1) + 8 := by
    simp [Shape.Index, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod]
  have h2 : (∑ σ : Bool × Bool × Bool, (g.count σ.1 σ.2.1 : ℝ)) ≤
      ∑ _σ : Bool × Bool × Bool, ((N : ℝ) / lam + 1) :=
    Finset.sum_le_sum fun σ _ => hcount _ _
  rw [Finset.sum_const, Finset.card_univ] at h2
  simp only [Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul] at h2
  push_cast at h2
  rw [h1]
  push_cast
  rw [mul_div_assoc]
  linarith

end SigmaModel.GapRingEntropyStep
