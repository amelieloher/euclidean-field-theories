module

public import SigmaModel.Proofs.Stiff.ScaledRemainder.Potential
public import SigmaModel.Defs.Stiff.Locality

/-!
# The pointwise bound for `ScaledRemainder` (P2:L2714–2716)

Taylor's formula at order eight for a derivative of `𝓑`, with the bounds of the derivatives of
order eight from the statement on the derivatives at the pole. The derivatives of the cutoff along
the segment occur only where a coordinate is of order `τ√b`, and there the loss `τ^(-8)` is below
the square of that coordinate.
-/

public section

open Finset SigmaModel.Stiff SigmaModel.Compact SigmaModel.Pred
open scoped Nat ContDiff

namespace SigmaModel.ScaledRemainder

variable {g : Grid} {d : ℕ}

/-- The weight of one fine site. -/
@[expose] noncomputable def weight (y : EuclidCoords g.X d) (x : g.X) : ℝ :=
  1 + ‖euclidSite y x‖ ^ 2

/-- The weighted sum of the coordinates seen from a block. -/
@[expose] noncomputable def spread (κ : ℝ) (Y : g.Y) (y : EuclidCoords g.X d) : ℝ :=
  ∑ c : EuclidCoord g.X d, Real.exp (-κ * siteDist Y (g.index c.1)) * (|y c| * weight y c.1)

theorem one_le_weight (y : EuclidCoords g.X d) (x : g.X) : 1 ≤ weight y x :=
  le_add_of_nonneg_right (sq_nonneg _)

theorem spread_nonneg (κ : ℝ) (Y : g.Y) (y : EuclidCoords g.X d) : 0 ≤ spread κ Y y :=
  sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _)
    (mul_nonneg (abs_nonneg _) (zero_le_one.trans (one_le_weight _ _)))

theorem one_le_siteWeight (rate : ℝ) (y : EuclidCoords g.X d) (Y : g.Y) :
    1 ≤ siteWeight rate y Y :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))

private theorem norm_site_smul_le {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (y : EuclidCoords g.X d)
    (x : g.X) : ‖euclidSite (t • y) x‖ ≤ ‖euclidSite y x‖ := by
  change ‖t • euclidSite y x‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg ht]
  exact mul_le_of_le_one_left (norm_nonneg _) ht1

private theorem siteWeight_smul_le (rate : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (y : EuclidCoords g.X d) (Y : g.Y) : siteWeight rate (t • y) Y ≤ siteWeight rate y Y := by
  unfold siteWeight
  refine add_le_add le_rfl (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_
    (Real.exp_nonneg _))
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_site_smul_le ht ht1 y x) 2

/-- The loss from the cutoff is below the product of the weights of the sites in the list. -/
private theorem cutLoss_le_prod {τ : ℝ} {y z : EuclidCoords g.X d} {m : ℕ}
    (I : Fin m → g.X ⊕ g.Y) (L : List (EuclidCoord g.X d))
    (hI : ∀ x, (∃ i, I i = .inl x) → ∃ c ∈ L, c.1 = x)
    (hz : ∀ x, τ / 32 ≤ ‖euclidSite z x‖ → (τ ^ m)⁻¹ ≤ ‖euclidSite y x‖ ^ 2) :
    cutLoss τ z I ≤ (L.map fun c => weight y c.1).prod := by
  have h1 (l : List (EuclidCoord g.X d)) : 1 ≤ (l.map fun c => weight y c.1).prod := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons]
      exact one_le_mul_of_one_le_of_one_le (one_le_weight _ _) ih
  unfold cutLoss
  split_ifs with h
  · obtain ⟨x, hx, hfar⟩ := h
    obtain ⟨c, hc, rfl⟩ := hI x hx
    refine (hz _ hfar).trans ((le_add_of_nonneg_left zero_le_one).trans ?_)
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hc
    rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons]
    refine le_trans ?_ (le_mul_of_one_le_left
      (mul_nonneg (zero_le_one.trans (one_le_weight _ _)) (zero_le_one.trans (h1 l₂))) (h1 l₁))
    exact le_mul_of_one_le_right (zero_le_one.trans (one_le_weight _ _)) (h1 l₂)
  · exact h1 L

/-- A bound with decay to each of `N` points gives decay in the sum of the distances. -/
private theorem le_prod_exp {N : ℕ} (hN : 0 < N) (hN8 : N ≤ 8) {a B rate : ℝ} (hB : 0 ≤ B)
    (hr : 0 ≤ rate) (m : Fin N → ℝ) (hm : ∀ i, 0 ≤ m i)
    (h : ∀ i, a ≤ B * Real.exp (-rate * m i)) :
    a ≤ B * ∏ i, Real.exp (-(rate / 8) * m i) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨i, -, hi⟩ := exists_max_image (univ : Finset (Fin N)) m univ_nonempty
  refine (h i).trans (mul_le_mul_of_nonneg_left ?_ hB)
  rw [← Real.exp_sum, Real.exp_le_exp, ← mul_sum]
  have hs : ∑ j, m j ≤ 8 * m i := by
    refine (sum_le_sum fun j _ => hi j (mem_univ _)).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN8) (hm i)
  nlinarith [mul_le_mul_of_nonneg_left hs hr]

/-- The bounds of the derivatives of total order eight of `𝓑` at parameter zero, in the form of
`PoleCoreJets`. -/
@[expose] def TopJets (D : ConditionalData g d) (C rate : ℝ)
    (J : List (g.Y × Fin d)) : Prop :=
  ∀ (z : EuclidCoords g.X d) (C' : List (EuclidCoord g.X d)), J.length + C'.length = 8 →
    let ls : List (g.X ⊕ g.Y) := J.map (fun k : g.Y × Fin d => (.inr k.1 : g.X ⊕ g.Y)) ++
      C'.map fun k : EuclidCoord g.X d => (.inl k.1 : g.X ⊕ g.Y)
    ∀ x₁ ∈ ls, ∀ x₂ ∈ ls,
      |euclidJet (fun θ z => D.poleCore (coordField θ) z) J C' 0 z| ≤
        C * cutLoss D.tests.τ z ls.get * siteWeight rate z (blockLabel g x₁) *
          Real.exp (-rate * siteDist (blockLabel g x₁) (blockLabel g x₂))

/-- Taylor's formula for a derivative of `𝓑` of order `n` between one and six. -/
theorem abs_remainder_le (D : ConditionalData g d) {C rate s : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ rate)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) {O : Set (Joint g d)} (hO : IsOpen O)
    (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) (core D) O) (hO0 : ∀ z, ((0, z) : Joint g d) ∈ O)
    (J : List (g.Y × Fin d)) (C₀ : List (EuclidCoord g.X d)) (hn : 1 ≤ J.length + C₀.length)
    (hn6 : J.length + C₀.length ≤ 6) (hB : TopJets D C rate J) (y : EuclidCoords g.X d)
    (hfar : ∀ x, D.tests.τ / 32 ≤ s * ‖euclidSite y x‖ →
      (D.tests.τ ^ 8)⁻¹ ≤ ‖euclidSite y x‖ ^ 2)
    (Y₁ : g.Y) (hY : Y₁ ∈ (J.map (fun k : g.Y × Fin d => (.inr k.1 : g.X ⊕ g.Y)) ++
      C₀.map fun k : EuclidCoord g.X d => (.inl k.1 : g.X ⊕ g.Y)).map (blockLabel g)) :
    |dirs (directions J C₀) (core D) (0, s • y) -
        taylorPoly (8 - (J.length + C₀.length)) (dirs (directions J C₀) (core D)) (0, s • y)| ≤
      s ^ (8 - (J.length + C₀.length)) * (C * siteWeight rate y Y₁ *
        (C₀.map fun c => weight y c.1).prod *
          spread (rate / 8) Y₁ y ^ (8 - (J.length + C₀.length))) := by
  set n := J.length + C₀.length with hndef
  set G := dirs (directions J C₀) (core D) with hGdef
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G O := contDiffOn_dirs hO hΦ _
  set N := 8 - n with hNdef
  have hN : N = (7 - n) + 1 := by omega
  set Q := (C₀.map fun c => weight y c.1).prod with hQ
  have hQ0 : 0 ≤ Q := by
    refine List.prod_nonneg fun a ha => ?_
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha
    exact zero_le_one.trans (one_le_weight _ _)
  set M := s ^ N * (C * siteWeight rate y Y₁ * Q * spread (rate / 8) Y₁ y ^ N) with hM
  have hW0 : 0 ≤ siteWeight rate y Y₁ := zero_le_one.trans (one_le_siteWeight _ _ _)
  have hM0 : 0 ≤ M := by
    have := spread_nonneg (rate / 8) Y₁ y
    positivity
  have hq : ∀ r ∈ Set.Icc (0 : ℝ) 1, r • ((0, s • y) : Joint g d) ∈ O := fun r _ => by
    rw [Prod.smul_mk, smul_zero]
    exact hO0 _
  have key : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      |dirs (List.replicate (7 - n + 1) ((0, s • y) : Joint g d)) G
        (r • ((0, s • y) : Joint g d))| ≤ M := by
    intro r hr01
    have hw : r • ((0, s • y) : Joint g d) = (0, (r * s) • y) := by
      rw [Prod.smul_mk, smul_zero, smul_smul]
    rw [← hN, hw, dirs_replicate_coords hO hG (hO0 _)]
    have hterm (cs : Fin N → EuclidCoord g.X d) :
        |dirs (List.ofFn fun i => dirE (.inr (cs i))) G (0, (r * s) • y)| ≤
          C * siteWeight rate y Y₁ * Q * ∏ i, (weight y (cs i).1 *
            Real.exp (-(rate / 8) * siteDist Y₁ (g.index (cs i).1))) := by
      set C' := List.ofFn cs ++ C₀ with hC'
      have hlen : J.length + C'.length = 8 := by
        rw [hC', List.length_append, List.length_ofFn]
        omega
      have hperm : ((List.ofFn fun i => dirE (κ := g.Y × Fin d) (.inr (cs i))) ++
          directions J C₀).Perm (directions J C') := by
        have h : (List.ofFn fun i => dirE (κ := g.Y × Fin d) (.inr (cs i))) =
            ((List.ofFn cs).map Sum.inr).map dirE := by
          rw [List.map_map, List.map_ofFn]
          rfl
        simp only [directions, h, hC', List.map_append, ← List.append_assoc]
        exact List.Perm.append_right _ List.perm_append_comm
      have he : dirs (List.ofFn fun i => dirE (.inr (cs i))) G (0, (r * s) • y) =
          euclidJet (fun θ z => D.poleCore (coordField θ) z) J C' 0 ((r * s) • y) := by
        rw [hGdef, ← dirs_append, dirs_perm hO hΦ hperm (hO0 _)]
        exact (euclidMixed_eq_dirs (fun θ z => D.poleCore (coordField θ) z) hO hΦ
          (J.map Sum.inl ++ C'.map Sum.inr) (hO0 _)).symm
      rw [he]
      obtain ⟨x₁, hx₁, rfl⟩ := List.mem_map.1 hY
      set ls : List (g.X ⊕ g.Y) := J.map (fun k : g.Y × Fin d => (.inr k.1 : g.X ⊕ g.Y)) ++
        C'.map fun k : EuclidCoord g.X d => (.inl k.1 : g.X ⊕ g.Y) with hls
      have hx₁' : x₁ ∈ ls := by
        rw [hls, hC', List.map_append]
        rcases List.mem_append.1 hx₁ with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_append_right _ h)
      have hcs (i : Fin N) : (.inl (cs i).1 : g.X ⊕ g.Y) ∈ ls := by
        refine List.mem_append_right _ (List.mem_map.2 ⟨cs i, ?_, rfl⟩)
        exact List.mem_append_left _ (List.mem_ofFn.2 ⟨i, rfl⟩)
      have hrs : 0 ≤ r * s := mul_nonneg hr01.1 hs
      have hrs1 : r * s ≤ 1 := (mul_le_mul hr01.2 hs1 hs zero_le_one).trans_eq (one_mul 1)
      have hlslen : ls.length = 8 := by
        rw [hls, List.length_append, List.length_map, List.length_map]
        exact hlen
      have hcut : cutLoss D.tests.τ ((r * s) • y) ls.get ≤
          (C'.map fun c => weight y c.1).prod := by
        refine cutLoss_le_prod _ _ (fun x hx => ?_) fun x hx => ?_
        · obtain ⟨i, hi⟩ := hx
          have hm : (.inl x : g.X ⊕ g.Y) ∈ ls := hi ▸ List.get_mem _ _
          rcases List.mem_append.1 hm with h | h
          · obtain ⟨k, -, hk⟩ := List.mem_map.1 h
            exact (Sum.inr_ne_inl hk).elim
          · obtain ⟨c, hc, hk⟩ := List.mem_map.1 h
            exact ⟨c, hc, Sum.inl.inj hk⟩
        · rw [hlslen]
          refine hfar x (hx.trans ?_)
          change ‖(r * s) • euclidSite y x‖ ≤ _
          rw [norm_smul, Real.norm_of_nonneg hrs]
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hs hr01.2) (norm_nonneg _)
      have hprod : (C'.map fun c => weight y c.1).prod = (∏ i, weight y (cs i).1) * Q := by
        rw [hC', List.map_append, List.prod_append, List.map_ofFn, List.prod_ofFn]
        rfl
      set X := C * cutLoss D.tests.τ ((r * s) • y) ls.get *
        siteWeight rate ((r * s) • y) (blockLabel g x₁) with hX
      set X' := C * ((∏ i, weight y (cs i).1) * Q) * siteWeight rate y (blockLabel g x₁)
        with hX'
      have hw0 : 0 ≤ ∏ i, weight y (cs i).1 :=
        prod_nonneg fun i _ => zero_le_one.trans (one_le_weight _ _)
      have hXX' : X ≤ X' := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (hcut.trans_eq hprod) hC)
          (siteWeight_smul_le rate hrs hrs1 y _)
          (zero_le_one.trans (one_le_siteWeight _ _ _))
          (mul_nonneg hC (mul_nonneg hw0 hQ0))
      have hX'0 : 0 ≤ X' := mul_nonneg (mul_nonneg hC (mul_nonneg hw0 hQ0)) hW0
      have h := le_prod_exp (a := |euclidJet (fun θ z => D.poleCore (coordField θ) z) J C' 0
          ((r * s) • y)|) (B := X') (rate := rate) (N := N) (by omega) (by omega) hX'0 hr
        (fun i => (siteDist (blockLabel g x₁) (g.index (cs i).1) : ℝ)) (fun _ => by positivity)
        fun i => (hB ((r * s) • y) C' hlen x₁ hx₁' (.inl (cs i).1) (hcs i)).trans
          (mul_le_mul_of_nonneg_right hXX' (Real.exp_nonneg _))
      refine h.trans_eq ?_
      rw [hX', prod_mul_distrib]
      ring
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hsum : (∑ cs : Fin N → EuclidCoord g.X d, ∏ i, (|y (cs i)| * (weight y (cs i).1 *
        Real.exp (-(rate / 8) * siteDist Y₁ (g.index (cs i).1))))) =
        spread (rate / 8) Y₁ y ^ N := by
      rw [spread, Fintype.sum_pow]
      refine sum_congr rfl fun cs _ => prod_congr rfl fun i _ => ?_
      ring
    rw [hM, ← hsum, mul_sum, mul_sum]
    refine sum_le_sum fun cs _ => ?_
    rw [abs_mul, abs_prod]
    refine (mul_le_mul_of_nonneg_left (hterm cs) (prod_nonneg fun i _ => abs_nonneg _)).trans_eq ?_
    have h1 : ∏ i, |(s • y) (cs i)| = s ^ N * ∏ i, |y (cs i)| := by
      have h (i : Fin N) : |(s • y) (cs i)| = s * |y (cs i)| := by
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hs]
      simp only [h, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    rw [h1, prod_mul_distrib (f := fun i => |y (cs i)|)]
    ring
  have h := abs_sub_taylorPoly_le hO hG ((0, s • y) : Joint g d) hq (7 - n) key
  rw [← hN] at h
  exact h.trans (div_le_self hM0 (by exact_mod_cast Nat.factorial_pos (7 - n)))

end SigmaModel.ScaledRemainder
