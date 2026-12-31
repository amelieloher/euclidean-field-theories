module

public import YMFlow.M3.Proofs.FieldEnergyS.InsT
public import YMFlow.M3.Proofs.FieldEnergyS.PiT

/-!
# l.fieldenergy, Part B: `𝒩` and `Π_𝔨` on `ℤ⁴` by insertion (B:29, B:55)

The limits `NZJ`, `PZJ` of the coefficients on the tori, for a path with the coefficients `(0, u, 0)`, are the insertions
of `u` into the Taylor series of `𝒩` and `Π_𝔨` on `ℤ⁴` (`NZJ_eq`, `PZJ_eq`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {u : FLab N → ℝ}

/-! ## More rules -/

theorem SJ.add {F G : Field ℤ (Lie N) → ℝ} (hF : SJ F u) (hG : SJ G u) :
    SJ (fun B => F B + G B) u ∧ ∀ n ≤ 2, YMFlow.Lib.Critical.jZ (fun B => F B + G B) u n = YMFlow.Lib.Critical.jZ F u n + YMFlow.Lib.Critical.jZ G u n := by
  have h : ∀ s ∈ (Finset.univ : Finset Bool), SJ (fun B => if s then F B else G B) u := fun s _ => by
    cases s
    · simpa using hG
    · simpa using hF
  have h1 := SJ.sum Finset.univ h
  have h2 := fun n (hn : n ≤ 2) => jZ_sum Finset.univ h hn
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true, Finset.sum_insert,
    if_true, Finset.sum_singleton, Bool.false_eq_true, if_false] at h1 h2
  exact ⟨h1, h2⟩

theorem SJ.neg {F : Field ℤ (Lie N) → ℝ} (hF : SJ F u) :
    SJ (fun B => -F B) u ∧ ∀ n ≤ 2, YMFlow.Lib.Critical.jZ (fun B => -F B) u n = -YMFlow.Lib.Critical.jZ F u n := by
  have e : (fun B => -F B) = fun B => (fun _ => (-1 : ℝ)) B * F B := by funext B; ring
  have hc := SJ.const (N := N) (u := u) (-1)
  rw [e]
  refine ⟨hc.mul hF, fun n hn => ?_⟩
  rw [jZ_mul hc hF hn, Finset.sum_eq_single (0, n)]
  · rw [jZ_const _ (by norm_num)]; simp
  · intro q hq hne
    have hq' := Finset.mem_antidiagonal.1 hq
    rw [jZ_const _ (by omega), if_neg, zero_mul]
    exact fun h0 => hne (Prod.ext h0 (by omega))
  · simp

/-- Sums over the labels with a property. -/
theorem tsum_target_sub {T : Type} (P : T → Prop) (f : T → ℝ) :
    ∑' τ, (if P τ then f τ else 0) = ∑' τ : {τ // P τ}, f τ.1 := by
  have h := tsum_subtype_eq_of_support_subset (f := fun τ => if P τ then f τ else 0) (s := {τ | P τ})
    fun τ hτ => by by_contra h; exact hτ (if_neg h)
  rw [← h]
  exact tsum_congr fun τ => if_pos τ.2

/-! ## The bounds of the factors -/

section Gauge

variable {T : Type} {TT : ℕ+ → Type} {b : ℕ} {G : GaugeCond N T TT} {δ c : ℝ} {C : ℕ → ℝ}
variable (hb : 0 < b) (htg : G.tgZ.IsRepOn (InCoarseZ b) (InCellB b)) (hG : IsGaugeCondOn (InCoarseZ b) G.tgZ δ c C G.onZ)
  (hN : 1 ≤ N) (hc : 0 < c) (H : HaarChart N) (hδ : 0 < δ)

include hG hN hc hδ in
theorem sj_k (hu : YMFlow.Lib.Critical.LG u) (τ : T) (i : FLab N) : SJ (fun B => G.onZ.k (expField B) τ i) u := by
  refine JB.sj (LocB.jb (y := G.tgZ.site τ) ⟨?_, _, _, mul_nonneg (kc_nonneg C N 2) (Real.exp_pos _).le, ?_, fun l hl =>
    k_dD hG hN hδ.le hc 2 τ i l hl⟩) hu
  · have := slice_k hG (flat_small hN hδ.le) τ i 2
    simp only [YMFlow.Lib.Critical.expMul_one] at this
    exact this
  · positivity

include hG hN hc hδ in
theorem sj_inv (hu : YMFlow.Lib.Critical.LG u) (φ : GLab N) (τ : T) : SJ (fun B => G.onZ.inv (expField B) φ τ) u := by
  refine JB.sj (LocB.jb (y := φ.1) ⟨?_, _, _, mul_nonneg (kc_nonneg C N 2) (Real.exp_pos _).le, ?_, fun l hl =>
    inv_dD hG hN hδ.le hc 2 φ τ l hl⟩) hu
  · have := slice_inv hG (flat_small hN hδ.le) φ τ 2
    simp only [YMFlow.Lib.Critical.expMul_one] at this
    exact this
  · positivity

include hG hN hc hδ in
/-- The derivatives of a term of `𝒩` on the labels. -/
theorem cfT_term_le (φ : GLab N) (i : FLab N) (n : ℕ) : ∃ K a : ℝ, 0 ≤ K ∧ 0 < a ∧ ∀ (τ : T) (ℓ : Fin n → FLab N),
    |YMFlow.Lib.Critical.cfT (fun B => G.onZ.inv (expField B) φ τ * G.onZ.k (expField B) τ i) n ℓ| ≤
      K * Real.exp (-(a * (pdist φ.1 (G.tgZ.site τ) : ℝ))) * ∏ r, Real.exp (-(a * (pdist φ.1 (ℓ r).1.1 : ℝ))) := by
  refine ⟨2 ^ n * kc C N n ^ 2, c / (n + 1) / (n + 1), by have := kc_nonneg C N n; positivity, by positivity,
    fun τ ℓ => ?_⟩
  rw [cfT_dD]
  refine (term_dD hG hN hδ.le hc n φ τ i _ (by simp)).trans ?_
  have h1 : ((List.ofFn fun r => Lib.Taylor.dirOf (ℓ r)).map (YMFlow.Lib.Critical.wt (c / (n + 1) / (n + 1)) φ.1)).prod =
      ∏ r, Real.exp (-(c / (n + 1) / (n + 1) * (pdist φ.1 (ℓ r).1.1 : ℝ))) := by
    rw [List.map_ofFn, List.prod_ofFn]
    refine Finset.prod_congr rfl fun r _ => ?_
    have h1 : ‖lieBasis N (ℓ r).2‖ = 1 := (lieBasis N).orthonormal.1 _
    simp [YMFlow.Lib.Critical.wt, Lib.Taylor.dirOf, h1]
  rw [h1]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_))
    (by have := kc_nonneg C N n; positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have h0 : (0 : ℝ) ≤ pdist (G.tgZ.site τ) i.1.1 := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

include hb htg hG hN hc hδ in
/-- The joint sum over the target labels and the labels of the insertion. -/
theorem summable_joint (hu : YMFlow.Lib.Critical.LG u) (φ : GLab N) (i : FLab N) (n : ℕ) :
    Summable fun p : {τ : T // G.tgZ.comp τ} × (Fin n → FLab N) =>
      YMFlow.Lib.Critical.cfT (fun B => G.onZ.inv (expField B) φ p.1.1 * G.onZ.k (expField B) p.1.1 i) n p.2 * ∏ r, u (p.2 r) := by
  obtain ⟨K, a, hK, ha, h⟩ := cfT_term_le hG hN hc hδ φ i n
  obtain ⟨M, hM⟩ := summable_target hb htg (tg := G.tgZ)
  have he : Summable fun x : Pt ℤ => Real.exp (-(a * (pdist φ.1 x : ℝ))) := by
    simpa only [YMFlow.Lib.LatticeSym.pdist_comm' φ.1] using YMFlow.Lib.Ward.summable_exp_pdist ha φ.1
  have h1 : Summable fun τ : {τ : T // G.tgZ.comp τ} => Real.exp (-(a * (pdist φ.1 (G.tgZ.site τ.1) : ℝ))) := by
    have h2 := (hM _ he fun _ => (Real.exp_pos _).le).1.comp_injective
      (Subtype.val_injective (p := G.tgZ.comp))
    exact h2.congr fun τ => if_pos τ.2
  have h2 := (YMFlow.Lib.Critical.hasSum_tuple_prod (hu.summable ha φ.1) (fun _ => by positivity) n).summable
  have h3 := (Summable.mul_of_nonneg h1 h2 (fun _ => (Real.exp_pos _).le)
    (fun _ => Finset.prod_nonneg fun _ _ => by positivity)).mul_left K
  refine Summable.of_norm_bounded h3 fun p => ?_
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  refine (mul_le_mul_of_nonneg_right (h p.1.1 p.2) (Finset.prod_nonneg fun _ _ => abs_nonneg _)).trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib]; ring

include hb htg hG hN hc H hδ

theorem cfT_nz (φ : GLab N) (i : FLab N) (hφ : ¬ InCoarseZ b φ.1) (n : ℕ) (ℓ : Fin n → FLab N) :
    YMFlow.Lib.Critical.cfT (fun B => gaugeNZ G.tgZ G.onZ b (expField B) φ i) n ℓ = ∑' τ : {τ : T // G.tgZ.comp τ},
      YMFlow.Lib.Critical.cfT (fun B => G.onZ.inv (expField B) φ τ.1 * G.onZ.k (expField B) τ.1 i) n ℓ := by
  have h := (clause7_gen hb htg hG hc H (by omega) hδ (fun r => (ℓ r).1) (fun r => lieBasis N (ℓ r).2) φ i).2
  unfold YMFlow.Lib.Critical.cfT
  rw [h, if_neg hφ]
  refine Eq.trans ?_ (tsum_target_sub G.tgZ.comp fun τ => dirDeriv (fun B => G.onZ.inv (expField B) φ τ *
    G.onZ.k (expField B) τ i) 0 (fun r => (ℓ r).1) fun r => lieBasis N (ℓ r).2)
  refine tsum_congr fun τ => ?_
  by_cases hτ : G.tgZ.comp τ
  · simp only [hτ, if_true]
  · simp only [hτ, if_false]
    exact dirDeriv_of_forall_zero (fun _ => rfl) _ _ _

/-- **The limit of the coefficients of `𝒩` is the insertion.** -/
theorem NZJ_eq (hu : YMFlow.Lib.Critical.LG u) {n : ℕ} (hn : n ≤ 2) (φ : GLab N) (i : FLab N) :
    NZJ b G (YMFlow.Lib.Critical.lnJ u) n φ i = YMFlow.Lib.Critical.jZ (fun B => gaugeNZ G.tgZ G.onZ b (expField B) φ i) u n := by
  unfold NZJ indR
  split_ifs with hφ
  · have e : (fun B : Field ℤ (Lie N) => gaugeNZ G.tgZ G.onZ b (expField B) φ i) = fun _ => 0 := by
      funext B; unfold gaugeNZ; rw [if_pos hφ]
    rw [e, jZ_const _ hn]; simp
  · have h1 := summable_joint hb htg hG hN hc hδ hu φ i 1
    have h2 := summable_joint hb htg hG hN hc hδ hu φ i 2
    rw [jZ_tsum (F := fun (τ : {τ : T // G.tgZ.comp τ}) B => G.onZ.inv (expField B) φ τ.1 * G.onZ.k (expField B) τ.1 i)
      (fun n _ ℓ => cfT_nz hb htg hG hN hc H hδ φ i hφ n ℓ) ?_ ?_ hn]
    · refine tsum_congr fun τ => ?_
      rw [jZ_mul (sj_inv hG hN hc hδ hu φ τ.1) (sj_k hG hN hc hδ hu τ.1 i) hn]
      rfl
    · refine (((Equiv.refl _).prodCongr (Equiv.funUnique (Fin 1) (FLab N)).symm).summable_iff.2 h1).congr fun p => ?_
      simp only [Function.comp_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Finset.univ_unique,
        Finset.prod_singleton]
      congr 2; funext r; fin_cases r; rfl
    · refine (((Equiv.refl _).prodCongr (finTwoArrowEquiv (FLab N)).symm).summable_iff.2 h2).congr fun p => ?_
      simp [Fin.prod_univ_two, finTwoArrowEquiv]

theorem sj_nz (hu : YMFlow.Lib.Critical.LG u) (φ : GLab N) (i : FLab N) : SJ (fun B => gaugeNZ G.tgZ G.onZ b (expField B) φ i) u :=
  (JB.sj (LocB.jb (locB_nz hb htg hG hN hc H hδ φ i 2))) hu

/-! ## The products `𝒟_e𝒩` -/

omit hb htg hG hN hc H hδ in
theorem KD_dder {d : ℕ} (sel : LieIdx N → (Fin d → LieIdx N) × LieIdx N) (i : FLab N) (φ : GLab N)
    (B : Field ℤ (Lie N)) : KD sel i φ B =
      gaugeDDerivZ (expField B) (fun r => (i.1, (sel i.2).1 r)) (i.1, (sel i.2).2) φ := rfl

omit hb htg hG hN hc H hδ in
theorem KD_zero {d : ℕ} (sel : LieIdx N → (Fin d → LieIdx N) × LieIdx N) (i : FLab N) {φ : GLab N} (hφ : φ ∉ ends i)
    (B : Field ℤ (Lie N)) : KD sel i φ B = 0 :=
  gaugeDDerivZ_eq_zero_of_not_mem _ (i.1, (sel i.2).2) (by rw [ends_congr (i := (i.1, (sel i.2).2)) (j := i) rfl]; exact hφ) _

omit hb htg hG hN hc H hδ in
theorem sj_KD (hu : YMFlow.Lib.Critical.LG u) {d : ℕ} (sel : LieIdx N → (Fin d → LieIdx N) × LieIdx N) (i : FLab N) (φ : GLab N) :
    SJ (KD sel i φ) u :=
  (JB.sj (LocB.jb ((LocB.congr (locB_dder (fun r => (i.1, (sel i.2).1 r)) (i.1, (sel i.2).2) φ 2)) fun B => (KD_dder sel i φ B).symm))) hu

/-- `Σ_φ 𝒟(i,φ)𝒩(φ,j)`, with the derivatives of `𝒟` selected by `sel`. -/
def DNZ (b : ℕ) (G : GaugeCond N T TT) {d : ℕ} (sel : LieIdx N → (Fin d → LieIdx N) × LieIdx N) (i j : FLab N)
    (B : Field ℤ (Lie N)) : ℝ := ∑ φ ∈ ends i, KD sel i φ B * gaugeNZ G.tgZ G.onZ b (expField B) φ j

theorem sj_DNZ (hu : YMFlow.Lib.Critical.LG u) {d : ℕ} (sel : LieIdx N → (Fin d → LieIdx N) × LieIdx N) (i j : FLab N) :
    SJ (DNZ b G sel i j) u :=
  SJ.sum (ends i) (F := fun φ B => KD sel i φ B * gaugeNZ G.tgZ G.onZ b (expField B) φ j) fun φ _ =>
    (sj_KD hu sel i φ).mul (sj_nz hb htg hG hN hc H hδ hu φ j)

/-- **The limit of the coefficients of `𝒟_e𝒩` is the insertion.** -/
theorem DNZ_eq (hu : YMFlow.Lib.Critical.LG u) {d : ℕ} (sel : LieIdx N → (Fin d → LieIdx N) × LieIdx N) {n : ℕ} (hn : n ≤ 2) (i j : FLab N) :
    YMFlow.Lib.Critical.cv (DZJ sel (YMFlow.Lib.Critical.lnJ u)) (NZJ b G (YMFlow.Lib.Critical.lnJ u)) n i j = YMFlow.Lib.Critical.jZ (DNZ b G sel i j) u n := by
  have h1 := jZ_sum (ends i) (F := fun φ B => KD sel i φ B * gaugeNZ G.tgZ G.onZ b (expField B) φ j)
    (fun φ _ => (sj_KD hu sel i φ).mul (sj_nz hb htg hG hN hc H hδ hu φ j)) hn
  refine Eq.trans ?_ h1.symm
  unfold YMFlow.Lib.Critical.cv
  rw [tsum_eq_sum (s := ends i) fun φ hφ => Finset.sum_eq_zero fun q hq => ?_]
  · refine Finset.sum_congr rfl fun φ _ => ?_
    rw [jZ_mul (sj_KD hu sel i φ) (sj_nz hb htg hG hN hc H hδ hu φ j) hn]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' := Finset.mem_antidiagonal.1 hq
    rw [NZJ_eq hb htg hG hN hc H hδ hu (by omega)]
    rfl
  · have hq' := Finset.mem_antidiagonal.1 hq
    have e : KD sel i φ = fun _ => 0 := funext fun B => KD_zero sel i hφ B
    have e2 : DZJ sel (YMFlow.Lib.Critical.lnJ u) q.1 i φ = 0 := by
      change YMFlow.Lib.Critical.jZ (KD sel i φ) u q.1 = 0
      rw [e, jZ_const _ (by omega)]; simp
    rw [e2, zero_mul]

omit hb htg hG hN hc H hδ in
theorem gaugeProjZ_DNZ (i j : FLab N) (B : Field ℤ (Lie N)) :
    gaugeProjZ G.tgZ G.onZ b (expField B) i j = (if i = j then 1 else 0) + -DNZ b G sel0 i j B := by
  unfold gaugeProjZ DNZ
  rw [tsum_eq_sum (s := ends i) fun φ hφ => by rw [dker_eq_zero_of_not_mem _ _ i hφ]; simp, ← sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [KD_sel0]
  split_ifs with h
  · unfold gaugeNZ; rw [if_pos h, mul_zero]
  · rfl

/-- **The limit of the coefficients of `Π_𝔨` is the insertion.** -/
theorem PZJ_eq (hu : YMFlow.Lib.Critical.LG u) {n : ℕ} (hn : n ≤ 2) (i j : FLab N) :
    PZJ b G (YMFlow.Lib.Critical.lnJ u) n i j = YMFlow.Lib.Critical.jZ (fun B => gaugeProjZ G.tgZ G.onZ b (expField B) i j) u n := by
  have h1 := (sj_DNZ hb htg hG hN hc H hδ hu sel0 i j).neg
  have e : (fun B => gaugeProjZ G.tgZ G.onZ b (expField B) i j) =
      fun B => (fun _ => if i = j then (1 : ℝ) else 0) B + (fun B => -DNZ b G sel0 i j B) B :=
    funext fun B => gaugeProjZ_DNZ i j B
  rw [e, ((SJ.const _).add h1.1).2 n hn, h1.2 n hn, jZ_const _ hn]
  unfold PZJ
  rw [DNZ_eq hb htg hG hN hc H hδ hu sel0 hn, sub_eq_add_neg]
  congr 1
  unfold oneK
  by_cases h0 : n = 0 <;> by_cases h5 : i = j <;> simp [h0, h5]

end Gauge

end YMFlow.M3.Proofs.FieldEnergyS
