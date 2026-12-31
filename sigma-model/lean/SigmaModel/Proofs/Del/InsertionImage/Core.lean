module

public import SigmaModel.Defs.Del.Insertion
public import SigmaModel.Defs.Hist.Observation
import SigmaModel.Proofs.Del.InsertionImage.Lattice
import SigmaModel.Proofs.Del.InsertionImage.Profile
import SigmaModel.Proofs.Moves.PenaltyJets.Bonds

/-!
# One configuration under the insertion, DelInsertionImage (P2:L3980, L3992–3995)

On the insertion event and the support of the compact weight, the inserted configuration
stays in the chart, keeps all cutoffs, and raises the energy by at most `4π + eps`. The flat
field increment is read on the constant extension and then carried back to the exterior.
-/

public section

namespace SigmaModel.DelInsertionImage

open Compact Del

variable {R : ℕ} [NeZero R]

/-- The fixed ratio and scale with the smallness which the scale provides. -/
structure Sizes (R : ℕ) (t : Tests) (K Cp eps ratio scale : ℝ) : Prop where
  ratio_one : 1 ≤ ratio
  scale_four : 4 ≤ scale
  side : 100000 * (ratio * scale + 1) < (R : ℝ)
  chord : (80 * ratio + Cp) / scale ≤ min t.ε (min (t.τ / 16) (1 / 2))
  weight : 200000 * ratio ^ 4 / scale ≤ t.T / 2
  energy : K * (2420 * ratio ^ 3) / scale ≤ eps / 8

private theorem ezero_lt {t : Tests} {q : Spins R 3} {x : Site R R} (hT : 0 < t.T)
    (h : t.χ q x ≠ 0) : t.Ezero q x < 2 * t.T := by
  by_contra hc
  exact h (t.cut.zero _ ((le_div_iff₀ hT).mpr (not_lt.mp hc)))

private theorem card_touching_le (A : Finset (Site R R)) :
    (Finset.univ.filter fun e : Bond R => e.1 ∈ A ∨ e.tip ∈ A).card ≤ 4 * A.card := by
  classical
  have hsub : (Finset.univ.filter fun e : Bond R => e.1 ∈ A ∨ e.tip ∈ A) ⊆
      A.biUnion fun x => Finset.univ.filter fun e : Bond R => e.1 = x ∨ e.tip = x := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at he ⊢
    rcases he with h | h
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩
  rw [mul_comm]
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _
    fun x _ => CompactPenaltyRegularity.card_bonds_at_le x)

/-- Replacing bonds touching `A` by short bonds raises the weighted energy by little. -/
private theorem weightedEnergy_le_add {rate κ : ℝ} (hrate : 0 ≤ rate) (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) (q q' : Spins R 3) (A : Finset (Site R R))
    (hin : ∀ e : Bond R, e.1 ∈ A ∨ e.tip ∈ A → chord q' e ≤ κ)
    (hout : ∀ e : Bond R, ¬(e.1 ∈ A ∨ e.tip ∈ A) → chord q' e = chord q e)
    (x : Site R R) :
    weightedEnergy rate q' x ≤ weightedEnergy rate q x + 4 * A.card * κ ^ 2 := by
  classical
  set B := Finset.univ.filter fun e : Bond R => e.1 ∈ A ∨ e.tip ∈ A with hB
  have hp : κ ^ Compact.p ≤ κ ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hκ hκ1 (by norm_num [Compact.p])
  have hchord (v : Spins R 3) (e : Bond R) : 0 ≤ chord v e := norm_nonneg _
  have hterm (e : Bond R) :
      Real.exp (-rate * bondDistance x e) * chord q' e ^ Compact.p ≤
        Real.exp (-rate * bondDistance x e) * chord q e ^ Compact.p +
          if e ∈ B then κ ^ 2 else 0 := by
    by_cases he : e.1 ∈ A ∨ e.tip ∈ A
    · have heB : e ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
      rw [ite_eq_left heB]
      have h1 : Real.exp (-rate * bondDistance x e) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate) (Nat.cast_nonneg _))
      have h2 : chord q' e ^ Compact.p ≤ κ ^ 2 :=
        (Real.rpow_le_rpow (hchord _ _) (hin e he) (by norm_num [Compact.p])).trans hp
      have h3 := mul_le_of_le_one_left (Real.rpow_nonneg (hchord q' e) Compact.p) h1
      have h4 : 0 ≤ Real.exp (-rate * bondDistance x e) * chord q e ^ Compact.p :=
        mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (hchord _ _) _)
      linarith
    · have heB : e ∉ B := fun h => he (Finset.mem_filter.mp h).2
      rw [ite_eq_right heB, add_zero, hout e he]
  refine (Finset.sum_le_sum fun e _ => hterm e).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  exact_mod_cast card_touching_le A

/-- The deterministic part of DelInsertionImage. -/
theorem insertion_pointwise {t : Tests} (hg : Hist.CutoffGuards (R := R) (n := 3) t)
    {ψ : ℝ → ℝ} {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame)
    {E : Spins R 3 → ℝ} {K Cp eps ratio scale err : ℝ} (hK : 0 ≤ K) (hCp : 0 ≤ Cp)
    (hz : Sizes R t K Cp eps ratio scale) (herr : err ≤ 3 * eps / 4)
    (hlip : ∀ (q q' : Spins R 3) (A : Finset (Site R R)), q ∈ chart t.τ →
      (∀ x ∉ A, q' x = q x) →
      (∀ e : Bond R, e.1 ∈ A ∨ e.tip ∈ A → chord q e ≤ t.τ / 2) →
      ∀ ε : ℝ, 0 ≤ ε → ε < t.τ / 8 → ε ≤ 1 / 2 → (∀ x, ‖(q' x : Amb 3) - q x‖ ≤ ε) →
      |E q' - E q| ≤ K * A.card * ε)
    (hround :
      let w := insertionProfile ψ (ratio * scale) scale (ContinuousLinearEquiv.refl ℝ E2)
      (∀ z, ‖w z‖ = 1) ∧
      (∀ z, 2 * ratio * scale ≤ ‖z‖ → w z = EuclideanSpace.single 2 1) ∧
      ∀ z z', ‖w z - w z'‖ ≤ Cp / scale * ‖z - z'‖)
    (p : Site R R) (phase : Sph 2) (sign : Fin 2) (q : Spins R 3)
    (hprof : ∀ (q' : Spins R 3) (b : Sph 3), q' ∈ chart t.τ → Ecut t.rate q' < 3 * t.T →
      (∀ x, ‖faceOffset p x - 0‖ ≤ 4 * ratio * scale → q' x = b) →
      |E (exactInsert ψ (ratio * scale) scale frame p 0 b phase sign q') - E q' -
        4 * Real.pi| ≤ err)
    (hfar : ∀ x, 2 * ratio * scale ≤ ‖faceOffset p x‖ →
      insertionMap ψ (ratio * scale) scale frame p (baseSite ratio scale p) phase sign q x = q x)
    (hq : q ∈ chart t.τ) (hχ : ∀ x, t.χ q x ≠ 0) (hev : q ∈ insertionEvent ratio scale p) :
    let T := insertionMap ψ (ratio * scale) scale frame p (baseSite ratio scale p) phase sign q
    T ∈ chart t.τ ∧ (∀ x, t.χ T x = t.χ q x) ∧ E T ≤ E q + (4 * Real.pi + eps) := by
  classical
  intro T
  obtain ⟨hratio, hscale, hside, hchordS, hweight, henergy⟩ := hz
  have hs0 : 0 < scale := by linarith
  have hs1 : 1 ≤ scale := by linarith
  have hr0 : 0 < ratio := by linarith
  have hDs : 4 ≤ ratio * scale := by nlinarith
  have hτ : 0 < t.τ := hg.1.2.2.2.2.1
  have hT : 0 < t.T := hg.1.2.2.2.2.2.2.2.1
  have hrate : 0 < t.rate := hg.1.2.2.2.2.2.2.2.2.1
  set N : ℤ := ⌈4 * ratio * scale⌉ + 2 with hNdef
  have hNlo : 4 * ratio * scale + 2 ≤ (N : ℝ) := by
    have := Int.le_ceil (4 * ratio * scale)
    rw [hNdef]; push_cast; linarith
  have hNhi : (N : ℝ) ≤ 5 * (ratio * scale) := by
    have := Int.ceil_lt_add_one (4 * ratio * scale)
    rw [hNdef]; push_cast; linarith
  have hN0 : 0 ≤ N := by
    have : (0 : ℝ) ≤ (N : ℝ) := by nlinarith
    exact_mod_cast this
  have hNR : 2 * (N + 1) < (R : ℤ) := by
    have : (2 * ((N : ℝ) + 1)) < (R : ℝ) := by linarith
    exact_mod_cast this
  set A := Finset.univ.filter fun x : Site R R => ‖faceOffset p x‖ ≤ 4 * ratio * scale with hA
  have memA (x : Site R R) : x ∈ A ↔ ‖faceOffset p x‖ ≤ 4 * ratio * scale := by
    simp [hA]
  have boxA (x : Site R R) (hx : x ∈ A) : InBox p (N - 1) x :=
    inBox_of_norm_le ((memA x).mp hx) (by push_cast; linarith)
  have boxBond (e : Bond R) (he : e.1 ∈ A ∨ e.tip ∈ A) : InBox p N e.1 ∧ InBox p N e.tip := by
    rcases he with h | h
    · have h1 := boxA _ h
      refine ⟨h1.mono (by omega), ?_⟩
      have := h1.add_step e.2
      rwa [sub_add_cancel] at this
    · have h1 := boxA _ h
      refine ⟨?_, h1.mono (by omega)⟩
      have := h1.sub_step e.2
      rw [sub_add_cancel] at this
      rwa [show e.tip - step R R e.2 = e.1 from add_sub_cancel_right _ _] at this
  set base := baseSite ratio scale p with hbase
  have boxBase : InBox p N base := by
    refine ⟨(Nat.ceil (7 * ratio * scale / 2) : ℤ), 0, ?_, ?_, ?_⟩
    · have h1 := Nat.ceil_lt_add_one (a := 7 * ratio * scale / 2) (by positivity)
      have h2 : (Nat.ceil (7 * ratio * scale / 2) : ℝ) ≤ (N : ℝ) := by linarith
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      exact_mod_cast h2
    · simpa using hN0
    · simp [hbase, baseSite]
  set b := q base with hb
  set δ := scale ^ (-4 : ℝ) with hδ
  set κ := 20 * ratio / scale ^ 3 with hκ
  have hκ0 : 0 < κ := by positivity
  have hδ' : δ = (scale ^ 4)⁻¹ := by
    rw [hδ, Real.rpow_neg hs0.le]
    norm_num
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg hs0.le _
  have hNδ : 4 * (N : ℝ) * δ ≤ κ := by
    have h1 : 4 * (N : ℝ) * δ ≤ 20 * (ratio * scale) * δ :=
      mul_le_mul_of_nonneg_right (by linarith) hδ0
    refine h1.trans_eq ?_
    rw [hδ', hκ]
    field_simp
  have hδκ : δ ≤ κ := by
    refine le_trans ?_ hNδ
    have : (1 : ℝ) ≤ 4 * (N : ℝ) := by nlinarith
    exact le_mul_of_one_le_left hδ0 this
  have hchordq (e : Bond R) (he : InBox p N e.1) (he' : InBox p N e.tip) : chord q e ≤ δ := by
    have hsq : (N : ℝ) + 1 / 2 ≤ (Nat.ceil (20 * ratio * scale) : ℝ) :=
      le_trans (by linarith) (Nat.le_ceil _)
    exact (hev e (mem_testSquare_of_inBox he (by omega) hsq)
      (mem_testSquare_of_inBox he' (by omega) hsq)).le
  have hosc (x : Site R R) (hx : InBox p N x) : ‖(q x : Amb 3) - b‖ ≤ κ :=
    (box_oscillation hδ0 q hchordq hx boxBase).trans hNδ
  -- smallness
  set m := min t.ε (min (t.τ / 16) (1 / 2)) with hm
  have hmε : m ≤ t.ε := min_le_left _ _
  have hmτ : m ≤ t.τ / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hm2 : m ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : 4 * κ + Cp / scale ≤ m := by
    refine le_trans ?_ hchordS
    have h1 : κ ≤ 20 * ratio / scale :=
      div_le_div_of_nonneg_left (by positivity) hs0 (le_self_pow₀ hs1 (by norm_num))
    have h2 : (80 * ratio + Cp) / scale = 4 * (20 * ratio / scale) + Cp / scale := by ring
    linarith
  have hCs : 0 ≤ Cp / scale := by positivity
  have hκm : κ ≤ m := by linarith
  -- the profile
  set w := fun x : Site R R =>
    profileAt ψ (ratio * scale) scale frame b phase sign (faceOffset p x) with hw
  have hw1 (x : Site R R) : ‖w x‖ = 1 :=
    (profileAt_norm hf ψ _ _ b phase sign _).trans (hround.1 _)
  have hwb (x : Site R R) (hx : 2 * ratio * scale ≤ ‖faceOffset p x‖) : w x = (b : Amb 3) :=
    profileAt_eq_base ψ _ _ frame b phase sign _ (hround.2.1 _ hx)
  have hwstep (e : Bond R) (he : InBox p N e.1) : ‖w e.1 - w e.tip‖ ≤ Cp / scale := by
    rw [hw]
    simp only
    rw [profileAt_sub_norm hf]
    refine (hround.2.2 _ _).trans (mul_le_of_le_one_right hCs ?_)
    exact norm_faceOffset_step he e.2 hNR
  have hTw (x : Site R R) : ‖(T x : Amb 3) - w x‖ = ‖(q x : Amb 3) - b‖ :=
    insertionMap_dist_profile hf ψ _ _ p base phase sign q x (faceOffset_ne_zero p x) (hw1 x)
  have h24 : 2 * ratio * scale ≤ 4 * ratio * scale := by nlinarith
  have hTfar (x : Site R R) (hx : x ∉ A) : T x = q x := by
    refine hfar x (h24.trans ?_)
    exact (lt_of_not_ge fun h => hx ((memA x).mpr h)).le
  -- the flattened configuration and its insertion
  set qh : Spins R 3 := fun x => if x ∈ A then b else q x with hqh
  set vh := exactInsert ψ (ratio * scale) scale frame p 0 b phase sign qh with hvh
  have hvh1 (x : Site R R) (hx : x ∈ A) : (vh x : Amb 3) = w x := by
    have hqx : qh x = b := ite_eq_left hx
    simp only [hvh, exactInsert, sub_zero]
    split_ifs with h1 h2
    · change hat (w x) = w x
      rw [hat, hw1, inv_one, one_smul]
    · exact absurd (show w x ≠ 0 from fun h => by simpa [h] using hw1 x) h2
    · rw [hqx, hwb x (le_trans (by rw [mul_assoc]) (not_lt.mp h1))]
  have hvh2 (x : Site R R) (hx : x ∉ A) : vh x = q x := by
    have hqx : qh x = q x := ite_eq_right hx
    have h1 : ¬‖faceOffset p x‖ < 2 * (ratio * scale) := fun h =>
      hx ((memA x).mpr (le_of_lt (h.trans_le (by rw [← mul_assoc]; exact h24))))
    simp only [hvh, exactInsert, sub_zero, ite_eq_right h1, hqx]
  have hTvh (x : Site R R) (hx : InBox p N x) : ‖(T x : Amb 3) - vh x‖ ≤ κ := by
    by_cases h : x ∈ A
    · rw [hvh1 x h, hTw]
      exact hosc x hx
    · rw [hTfar x h, hvh2 x h, sub_self, norm_zero]
      exact hκ0.le
  -- the chords
  have htouch (e : Bond R) (he : e.1 ∈ A ∨ e.tip ∈ A) :
      chord q e ≤ κ ∧ chord qh e ≤ κ ∧ chord T e ≤ m ∧ chord vh e ≤ m := by
    obtain ⟨h1, h2⟩ := boxBond e he
    have hq1 := (hchordq e h1 h2).trans hδκ
    have hT2 : chord T e ≤ 2 * κ + Cp / scale := by
      have ha := norm_sub_le_norm_sub_add_norm_sub (T e.1 : Amb 3) (w e.1) (T e.tip)
      have hc := norm_sub_le_norm_sub_add_norm_sub (w e.1) (w e.tip) (T e.tip)
      rw [hTw] at ha
      rw [norm_sub_rev (w e.tip), hTw] at hc
      have := hosc _ h1
      have := hosc _ h2
      have := hwstep e h1
      change ‖(T e.1 : Amb 3) - T e.tip‖ ≤ _
      linarith
    refine ⟨hq1, ?_, by linarith, ?_⟩
    · change ‖(qh e.1 : Amb 3) - qh e.tip‖ ≤ κ
      by_cases ha : e.1 ∈ A <;> by_cases hc : e.tip ∈ A
      · simp only [hqh, ite_eq_left ha, ite_eq_left hc, sub_self, norm_zero, hκ0.le]
      · simp only [hqh, ite_eq_left ha, ite_eq_right hc]
        rw [norm_sub_rev]; exact hosc _ h2
      · simp only [hqh, ite_eq_right ha, ite_eq_left hc]
        exact hosc _ h1
      · exact absurd he (not_or.mpr ⟨ha, hc⟩)
    · change ‖(vh e.1 : Amb 3) - vh e.tip‖ ≤ m
      have ha := norm_sub_le_norm_sub_add_norm_sub (vh e.1 : Amb 3) (T e.1) (vh e.tip)
      have hc := norm_sub_le_norm_sub_add_norm_sub (T e.1 : Amb 3) (T e.tip) (vh e.tip)
      rw [norm_sub_rev (vh e.1 : Amb 3) (T e.1)] at ha
      have := hTvh _ h1
      have := hTvh _ h2
      change ‖(T e.1 : Amb 3) - T e.tip‖ ≤ _ at hT2
      linarith
  have hsame (v : Spins R 3) (hv : ∀ x ∉ A, v x = q x) (e : Bond R)
      (he : ¬(e.1 ∈ A ∨ e.tip ∈ A)) : chord v e = chord q e := by
    rw [not_or] at he
    simp only [chord, hv _ he.1, hv _ he.2]
  have hqhfar (x : Site R R) (hx : x ∉ A) : qh x = q x := ite_eq_right hx
  have hchart (v : Spins R 3) (hv : ∀ x ∉ A, v x = q x)
      (h : ∀ e : Bond R, e.1 ∈ A ∨ e.tip ∈ A → chord v e ≤ m) : v ∈ chart t.τ := by
    intro e
    by_cases he : e.1 ∈ A ∨ e.tip ∈ A
    · exact (h e he).trans_lt (by linarith)
    · rw [hsame v hv e he]; exact hq e
  have hTc : T ∈ chart t.τ := hchart T hTfar fun e he => (htouch e he).2.2.1
  have hqhc : qh ∈ chart t.τ :=
    hchart qh hqhfar fun e he => (htouch e he).2.1.trans hκm
  have hvhc : vh ∈ chart t.τ := hchart vh hvh2 fun e he => (htouch e he).2.2.2
  refine ⟨hTc, fun x => ?_, ?_⟩
  · have hE : t.Ezero T x = t.Ezero q x := by
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : e.1 ∈ A ∨ e.tip ∈ A
      · obtain ⟨h1, -, h3, -⟩ := htouch e he
        rw [t.chordCut.one _ (h3.trans hmε), t.chordCut.one _ ((h1.trans hκm).trans hmε)]
        simp
      · rw [hsame T hTfar e he]
    simp only [Tests.χ, hE]
  -- the number of changed sites
  have hcard : (A.card : ℝ) ≤ 121 * (ratio * scale) ^ 2 := by
    have h1 := card_le_of_inBox (p := p) hN0 A fun x hx => (boxA x hx).mono (by omega)
    have h2 : (2 * (N : ℝ) + 1) ^ 2 ≤ (11 * (ratio * scale)) ^ 2 := by
      have : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN0
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    exact h1.trans (h2.trans_eq (by ring))
  have hEcut : Ecut t.rate qh < 3 * t.T := by
    have hA2 : 4 * (A.card : ℝ) * κ ^ 2 ≤ t.T / 2 := by
      refine le_trans ?_ hweight
      have h1 : 4 * (A.card : ℝ) * κ ^ 2 ≤ 4 * (121 * (ratio * scale) ^ 2) * κ ^ 2 := by
        gcongr
      have h2 : 4 * (121 * (ratio * scale) ^ 2) * κ ^ 2 = 193600 * ratio ^ 4 / scale ^ 4 := by
        rw [hκ]; field_simp; ring
      have h3 : 193600 * ratio ^ 4 / scale ^ 4 ≤ 200000 * ratio ^ 4 / scale :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hs0
          (le_self_pow₀ hs1 (by norm_num))
      linarith
    refine (ciSup_le fun x => ?_).trans_lt (show 2 * t.T + t.T / 100 + t.T / 2 < 3 * t.T by
      linarith)
    have h1 := weightedEnergy_le_add hrate.le hκ0 (by linarith) q qh A
      (fun e he => (htouch e he).2.1) (hsame qh hqhfar) x
    have h2 := (hg.2.2 q x).2
    have h3 := ezero_lt hT (hχ x)
    linarith
  have hflat : ∀ x, ‖faceOffset p x - 0‖ ≤ 4 * ratio * scale → qh x = b := fun x hx => by
    rw [sub_zero] at hx
    exact ite_eq_left ((memA x).mpr hx)
  have hmain := (abs_le.mp (hprof qh b hqhc hEcut hflat)).2
  rw [← hvh] at hmain
  have hκτ : κ < t.τ / 8 := by linarith
  have hstep : K * A.card * κ ≤ eps / 8 := by
    refine le_trans ?_ henergy
    have h1 : K * A.card * κ ≤ K * (121 * (ratio * scale) ^ 2) * κ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hK) hκ0.le
    refine h1.trans_eq ?_
    rw [hκ]; field_simp; ring
  have h1 := (abs_le.mp (hlip q qh A hq hqhfar
    (fun e he => (htouch e he).1.trans (by linarith)) κ hκ0.le hκτ (by linarith)
    (fun x => by
      by_cases hx : x ∈ A
      · rw [show qh x = b from ite_eq_left hx, norm_sub_rev]
        exact hosc x ((boxA x hx).mono (by omega))
      · rw [hqhfar x hx, sub_self, norm_zero]; exact hκ0.le))).2
  have h2 := (abs_le.mp (hlip vh T A hvhc
    (fun x hx => (hTfar x hx).trans (hvh2 x hx).symm)
    (fun e he => (htouch e he).2.2.2.trans (by linarith)) κ hκ0.le hκτ (by linarith)
    (fun x => by
      by_cases hx : x ∈ A
      · exact hTvh x ((boxA x hx).mono (by omega))
      · rw [hTfar x hx, hvh2 x hx, sub_self, norm_zero]; exact hκ0.le))).2
  linarith

end SigmaModel.DelInsertionImage
