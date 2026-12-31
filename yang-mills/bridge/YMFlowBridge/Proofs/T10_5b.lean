import YMFlowBridge.Statements.Admissible
import YMFlowBridge.Statements.Group
import Simple

/-!
# Proof of T10.5(b)

The identity orientation supplies the clipped coercive term. All orientations
have the same absolute budget for the masked atom errors.
-/

namespace Bridge.T10_5b

open YM YM.RG YM.RG.Supply YM.Lattice YM.Wilson YMFlow Filter
open scoped BigOperators

private theorem placed_le {s : Side} {Gg : Gauge} {k : ℕ} (a : Atom Gg k)
    (p : BudgetPoint) (U : Config Gg s) (x : Lattice.Site s) :
    |a.placed p U x| ≤ a.magnitude * p.threshold ^ k := by
  by_cases hh : Healthy p.threshold (a.footprint x) U
  · have leg (i : Fin k) (j : Gg.ColorIndex) : |(a.leg i).atSite U x j| ≤ p.threshold := by
      have hm : wrap s (a.leg i).offset + x ∈ a.footprint x := by
        apply Finset.mem_image_of_mem
        apply Finset.mem_insert_of_mem
        apply Finset.mem_biUnion.mpr
        exact ⟨i, Finset.mem_univ _, Finset.mem_union_right _ (by simp [visits, square])⟩
      have ht : wrap s (a.leg i).offset + x ∈ touched
          (wrap s (a.leg i).offset + x, (a.leg i).plaq) := by
        simp [touched, visits, square]
      have hc : Gg.chord (faceValue U (wrap s (a.leg i).offset + x, (a.leg i).plaq))
          ≤ p.threshold := le_of_not_gt fun h =>
        Finset.disjoint_left.mp hh hm ((flags_spec _ _ _).mpr ⟨_, ht, h⟩)
      calc
        _ = |inner ℝ (EuclideanSpace.basisFun Gg.ColorIndex ℝ j) ((a.leg i).atSite U x)| := by
          simp only [EuclideanSpace.basisFun_inner]
        _ ≤ ‖(a.leg i).atSite U x‖ := (abs_real_inner_le_norm _ _).trans <| by
          rw [OrthonormalBasis.norm_eq_one, one_mul]
        _ ≤ _ := by
          rw [Slot.atSite, Slot.eval, Gg.norm_adjoint]
          exact (Gg.curvature_norm _).trans (by simpa only [faceValue, travel_at] using hc)
    rw [Atom.placed, masked_eq _ _ _ _ hh]
    unfold Atom.unmasked Atom.poly Atom.magnitude
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul, Finset.abs_prod]
    refine mul_le_mul_of_nonneg_left (?_ : _ ≤ p.threshold ^ k) (abs_nonneg _)
    simpa using Finset.prod_le_prod (s := Finset.univ) (fun _ _ => abs_nonneg _) (fun i _ => leg i (b i))
  · rw [Atom.placed, masked_ne _ _ _ _ hh, abs_zero]
    unfold Atom.magnitude
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (pow_nonneg p.threshold_pos.le _)

private theorem atom_le {s : Side} {Gg : Gauge} {k : ℕ} {σ C : ℝ} (f : ℕ → Atom Gg k)
    (hσ : 0 < σ) (hb : SumBudget (fun i => (f i).budget σ) C)
    (p : BudgetPoint) (U : Config Gg s) (x : Lattice.Site s) :
    -(C * p.threshold ^ k) ≤ PathData.atomSeries f p U x := by
  have h (i : ℕ) : |(f i).placed p U x| ≤ (f i).budget σ * p.threshold ^ k :=
    (placed_le _ _ _ _).trans (mul_le_mul_of_nonneg_right ((f i).lower_budget _ hσ) (pow_nonneg p.threshold_pos.le _))
  have hs := hb.2.1.mul_right (p.threshold ^ k)
  have ht := hs.of_nonneg_of_le (fun i => abs_nonneg ((f i).placed p U x)) h
  have hsum : (∑' i, (f i).budget σ * p.threshold ^ k) ≤ C * p.threshold ^ k := by
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right hb.2.2 (pow_nonneg p.threshold_pos.le _)
  have hn := (norm_tsum_le_tsum_norm (f := fun i => (f i).placed p U x) (by simpa [Real.norm_eq_abs] using ht)).trans
    ((ht.tsum_le_tsum h hs).trans hsum)
  exact (neg_le_neg (show |PathData.atomSeries f p U x| ≤ C * p.threshold ^ k by
    simpa only [PathData.atomSeries, Real.norm_eq_abs] using hn)).trans (neg_abs_le _)

private theorem additive_le {s : Side} {Gg : Gauge} {A : Activities Gg s} {p : BudgetPoint} {δ : ℝ}
    (H : A.EBound p δ) (U : Config Gg s) :
    -(δ * (Fintype.card (Lattice.Site s) : ℝ)) ≤ A.additive p U := by
  classical
  obtain ⟨b, hb, h⟩ := H
  let q (x : Lattice.Site s) (i : ℕ) := if (A.reg i).site = x then p.mass (A.reg i).support (b i) else 0
  have hs : Summable (fun i => ∑ x, q x i) := summable_sum fun x _ => (h x).2.1
  have hi (i : ℕ) : |A.regularOccurrence p i U| ≤ ∑ x, q x i := by
    simp only [q, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    refine le_trans ?_ (p.loMass _ _ (hb i).1)
    by_cases hh : Healthy p.threshold (A.reg i).support U
    · rw [Activities.regularOccurrence, masked_eq _ _ _ _ hh, ← Real.norm_eq_abs]
      exact (hb i).2 U hh [] (Nat.zero_le _) (by simp)
    · rw [Activities.regularOccurrence, masked_ne _ _ _ _ hh, abs_zero]
      exact (hb i).1
  have ht := hs.of_nonneg_of_le (fun i => abs_nonneg (A.regularOccurrence p i U)) hi
  have hsum : ∑' i, ∑ x, q x i ≤ δ * (Fintype.card (Lattice.Site s) : ℝ) := by
    rw [Summable.tsum_finsetSum (fun x _ => (h x).2.1)]
    calc
      _ ≤ ∑ _x : Lattice.Site s, δ := Finset.sum_le_sum fun x _ => (h x).2.2
      _ = _ := by simp [mul_comm]
  have hn := (norm_tsum_le_tsum_norm (f := fun i => A.regularOccurrence p i U) (by simpa [Real.norm_eq_abs] using ht)).trans
    ((ht.tsum_le_tsum hi hs).trans hsum)
  exact (neg_le_neg (show |A.additive p U| ≤ _ by
    simpa only [Activities.additive, Real.norm_eq_abs] using hn)).trans (neg_abs_le _)

private theorem clipped_le (c : Clip) {t z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) :
    c.linear * min (z ^ 2) (t / 2 * z) ≤ PathData.clipped c t z := by
  unfold PathData.clipped
  split
  · have hc : c.linear ≤ c.direct / 2 := by linarith [c.kink, c.quadratic_pos]
    calc
      _ ≤ c.linear * z ^ 2 := mul_le_mul_of_nonneg_left (min_le_left ..) c.tail_pos.le
      _ ≤ _ := by rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  · calc
      _ ≤ c.linear * (t / 2 * z) := mul_le_mul_of_nonneg_left (min_le_right ..) c.tail_pos.le
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hz) c.tail_pos.le

private theorem base_le {s : Side} {Gg : Gauge} (R : PathData Gg) (c : Clip) (p : BudgetPoint)
    (U : Config Gg s) (q : Face (Per s)) :
    c.linear * min (Gg.chord (faceValue U q) ^ 2) (p.threshold / 2 * Gg.chord (faceValue U q))
      ≤ R.baseTerm c p U q := by
  refine (clipped_le c p.threshold_pos.le (Gg.chord_nonneg _)).trans ?_
  unfold PathData.baseTerm
  exact le_add_of_nonneg_right (by split <;> positivity)

private theorem travel_flat {R K : Type} [CommRing R] [Group K] (x : Four R) (w : Walk) :
    travel (1 : Links R K) x w = 1 := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih => simp [travel, ih, Step.read]

private theorem face_flat {R K : Type} [CommRing R] [Group K] (q : Face R) :
    faceValue (1 : Links R K) q = 1 := travel_flat _ _

private theorem slot_flat {s : Side} {Gg : Gauge} (a : Slot) (x : Lattice.Site s) :
    a.atSite (1 : Config Gg s) x = 0 := by
  have he : expandAt x (1 : Config Gg s) = 1 := rfl
  rw [Slot.atSite, he, Slot.eval, face_flat]
  apply norm_eq_zero.mp
  rw [Gg.norm_adjoint]
  exact le_antisymm ((Gg.curvature_norm _).trans_eq Gg.chord_one) (norm_nonneg _)

private theorem atom_flat {s : Side} {Gg : Gauge} {k : ℕ} (hk : k ≠ 0)
    (a : Atom Gg k) (p : BudgetPoint) (x : Lattice.Site s) :
    a.placed p (1 : Config Gg s) x = 0 := by
  unfold Atom.placed
  by_cases hh : Healthy p.threshold (a.footprint x) (1 : Config Gg s)
  · rw [masked_eq _ _ _ _ hh]
    simp [Atom.unmasked, Atom.poly, slot_flat, hk]
  · exact masked_ne _ _ _ _ hh

private theorem flat_eval {s : Side} {Gg : Gauge} (u : Rep Gg s)
    (hr : u.activities.RegularFamily u.p) :
    u.eval 1 = Real.exp (u.v * Fintype.card (Lattice.Site s)) := by
  classical
  have hp (g : Signed) : pull g (0 : Lattice.Site s) (1 : Config Gg s) = 1 := by
    funext e
    simp [pull, Step.read]
  have hb (q : Face (Per s)) : u.path.baseTerm u.clip u.p (1 : Config Gg s) q = 0 := by
    have he : u.path.ell (1 : Config Gg s) q = 0 := by
      simp [PathData.ell, PathData.ellTerms, slot_flat]
    simp [PathData.baseTerm, face_flat, PathData.clipped, u.p.threshold_pos.le, he]
  have hg : flags u.p.threshold (1 : Config Gg s) = ∅ := by
    ext x
    simp [flags_spec, face_flat, u.p.threshold_pos.not_gt]
  have ha (i : ℕ) : u.activities.regularOccurrence u.p i 1 = 0 := by
    rw [Activities.regularOccurrence, masked_eq _ _ _ _ (by simp [Healthy, hg]), hr.at_flat]
  simp [Rep.eval, Rep.exponent, Activities.gas_one _ _ hg, Activities.additive, ha,
    PathData.inChannels, hp, PathData.principal, hb, PathData.atomSeries, atom_flat]

private theorem chord_read {n : ℕ} {s : Side} (h0d : T0d.Stmt)
    (U : Field (Torus s) (SU (n + 2))) (q : Face (Per s)) :
    (G n).chord (faceValue (read U) q) = absSU (hol U q) := by
  rw [← (h0d n (hol U q)).2]
  congr 1
  simp [faceValue, square, travel, Step.vec, posDir, negDir, Step.read, Step.used, hol, read,
    toEl_mul, toEl_inv, mul_assoc, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  rfl

private theorem channel_le {s : Side} {Gg : Gauge} (u : Rep Gg s) {σ C Λ : ℝ}
    (H : u.path.Bounds u.clip σ C Λ) (hβ : 0 ≤ u.beta) (U : Config Gg s) :
    u.beta * u.clip.linear / (Fintype.card Signed : ℝ) *
      (∑ q : Face (Per s), min (Gg.chord (faceValue U q) ^ 2)
        (u.p.threshold / 2 * Gg.chord (faceValue U q))) -
      (u.beta * (C * u.p.threshold ^ 3 + C * u.p.threshold ^ 4) + Λ * u.p.threshold ^ 2) *
        (Fintype.card (Lattice.Site s) : ℝ)
      ≤ u.path.inChannels u.clip u.p u.beta U := by
  classical
  let V (g : Signed) := pull g (0 : Lattice.Site s) U
  let base (g : Signed) := u.beta * ∑ q, u.path.baseTerm u.clip u.p (V g) q
  let err := (u.beta * (C * u.p.threshold ^ 3 + C * u.p.threshold ^ 4) + Λ * u.p.threshold ^ 2) *
    (Fintype.card (Lattice.Site s) : ℝ)
  have hc (g : Signed) : base g - err ≤ u.path.principal u.clip u.p u.beta (V g) := by
    have h₃ := atom_le u.path.cubic H.width H.three u.p (V g)
    have h₄ := atom_le u.path.quartic H.width H.four u.p (V g)
    have h₂ := atom_le u.path.loop H.width H.two u.p (V g)
    have h34 := Finset.sum_le_sum (s := (Finset.univ : Finset (Lattice.Site s)))
      (fun x _ => add_le_add (h₃ x) (h₄ x))
    have h2 := Finset.sum_le_sum (s := (Finset.univ : Finset (Lattice.Site s))) fun x _ => h₂ x
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h34 h2
    have hh := mul_le_mul_of_nonneg_left h34 hβ
    unfold base err PathData.principal
    linarith only [hh, h2]
  have hb (g : Signed) : 0 ≤ base g := by
    refine mul_nonneg hβ (Finset.sum_nonneg fun q _ => le_trans ?_ (base_le _ _ _ _ _))
    exact mul_nonneg u.clip.tail_pos.le (le_min (sq_nonneg _)
      (mul_nonneg (half_pos u.p.threshold_pos).le (Gg.chord_nonneg _)))
  have hi := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := (Finset.univ : Finset (Face (Per s)))) fun q _ =>
      base_le u.path u.clip u.p U q) hβ
  have hv : V 1 = U := by
    change pull 1 0 U = U
    rw [pull_one]
    funext e
    simp [Lattice.translate]
  rw [← Finset.mul_sum] at hi
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset Signed)) fun g _ => hc g
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hn : (0 : ℝ) < Fintype.card Signed := by exact_mod_cast Fintype.card_pos (α := Signed)
  unfold PathData.inChannels
  rw [← div_eq_inv_mul, le_div_iff₀ hn]
  have h1 := Finset.single_le_sum (fun g (_ : g ∈ (Finset.univ : Finset Signed)) => hb g)
    (Finset.mem_univ (1 : Signed))
  unfold base at h1
  rw [hv] at h1
  calc
    _ = u.beta * (u.clip.linear * (∑ q : Face (Per s), min (Gg.chord (faceValue U q) ^ 2)
        (u.p.threshold / 2 * Gg.chord (faceValue U q)))) - (Fintype.card Signed : ℝ) * err := by
      change (_ / _ * _ - err) * _ = _
      rw [sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hn.ne']
      ring
    _ ≤ _ := (sub_le_sub_right (hi.trans h1) _).trans hsum

private theorem numerical_floor (C : ℝ) :
    ∃ B : ℝ, ∀ h : ℝ, B ≤ h → 1 ≤ h →
      let y := Real.log h
      Real.log y ^ 2 ≤ y / 16 ∧ 5 ≤ Real.log y ∧
        6 * C + 4 ≤ Real.exp (y / 8 - Real.log 3 / 8) := by
  have hlog := Real.tendsto_log_atTop
  have hl := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound (show 0 < (1 / 16 : ℝ) by norm_num)
  have hev := (hlog.atTop_div_const (show 0 < (8 : ℝ) by norm_num)).eventually_ge_atTop
    (6 * C + 4 + Real.log 3 / 8)
  have hevent := (hlog.eventually hl).and ((hlog.comp hlog).eventually_ge_atTop (5 : ℝ) |>.and hev)
  obtain ⟨B, hB⟩ := eventually_atTop.mp hevent
  refine ⟨B, fun h hh h1 => ?_⟩
  obtain ⟨ha, hb, hc⟩ := hB h hh
  have hy : 0 ≤ Real.log h := Real.log_nonneg h1
  refine ⟨?_, hb, ?_⟩
  · simpa [Real.norm_eq_abs, abs_of_nonneg hy, abs_of_nonneg (sq_nonneg (Real.log (Real.log h))), div_eq_mul_inv,
      mul_comm] using ha
  · linarith only [hc, Real.add_one_le_exp (Real.log h / 8 - Real.log 3 / 8)]

private theorem error_le {C h α t Λ δ : ℝ} (hC : 0 ≤ C) (hh : 1 ≤ h)
    (hα : 0 ≤ α) (hα' : α ≤ 3 * h) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ht' : t ≤ Real.exp (-(5 / 12) * Real.log h))
    (hΛ : Λ ≤ 2 * Real.exp (Real.log h / 4))
    (hδ : δ ≤ Real.exp (-(Real.log h)))
    (hg : 5 ≤ Real.log (Real.log h)) :
    α * (C * t ^ 3 + C * t ^ 4) + Λ * t ^ 2 + δ +
        Real.exp (-Real.exp (Real.log (Real.log h) ^ 2 / 5)) ≤
      (6 * C + 4) * Real.exp (-(Real.log h) / 4) := by
  let y := Real.log h
  have hy : 0 ≤ y := Real.log_nonneg hh
  have ht4 : t ^ 4 ≤ t ^ 3 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg ht _) ht1
  have ht3 : t ^ 3 ≤ Real.exp (-(5 / 4) * y) := by
    calc
      _ ≤ Real.exp (-(5 / 12) * y) ^ 3 := pow_le_pow_left₀ ht ht' _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have ht2 : t ^ 2 ≤ Real.exp (-(5 / 6) * y) := by
    calc
      _ ≤ Real.exp (-(5 / 12) * y) ^ 2 := pow_le_pow_left₀ ht ht' _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hc : α * (C * t ^ 3 + C * t ^ 4) ≤ 6 * C * Real.exp (-y / 4) := by
    calc
      _ ≤ (3 * h) * (C * Real.exp (-(5 / 4) * y) + C * Real.exp (-(5 / 4) * y)) :=
        mul_le_mul hα' (add_le_add (mul_le_mul_of_nonneg_left ht3 hC)
          (mul_le_mul_of_nonneg_left (ht4.trans ht3) hC)) (by positivity) (hα.trans hα')
      _ = _ := by
        have hx := Real.exp_log (lt_of_lt_of_le zero_lt_one hh)
        change Real.exp y = h at hx
        have he : Real.exp y * Real.exp (-(5 / 4) * y) = Real.exp (-y / 4) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [← he, ← hx]
        ring
  have hl : Λ * t ^ 2 ≤ 2 * Real.exp (-y / 4) := by
    calc
      _ ≤ (2 * Real.exp (y / 4)) * Real.exp (-(5 / 6) * y) :=
        mul_le_mul hΛ ht2 (sq_nonneg _) (by positivity)
      _ = 2 * Real.exp (y / 4 + -(5 / 6) * y) := by rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  have hfast : y ≤ Real.exp (Real.log y ^ 2 / 5) := by
    have hy' : 0 < y := zero_lt_one.trans ((Real.log_pos_iff hy).mp (by linarith))
    conv_lhs => rw [← Real.exp_log hy']
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hslow : Real.exp (-y) ≤ Real.exp (-y / 4) := Real.exp_le_exp.mpr (by linarith)
  have hg' := (Real.exp_le_exp.mpr (neg_le_neg hfast)).trans hslow
  linarith only [hc, hl, hδ.trans hslow, hg']

private theorem calendar_bounds {Gg : Gauge} (a : Levels Gg) (i : ℕ)
    (hh : 1 ≤ a.clock.hatBeta i)
    (hm : Real.log (Real.log (a.clock.hatBeta i)) ^ 2 ≤ Real.log (a.clock.hatBeta i) / 16) :
    a.clock.threshold i ≤ Real.exp (-(5 / 12) * Real.log (a.clock.hatBeta i)) ∧
    a.clock.loopCap i ≤ 2 * Real.exp (Real.log (a.clock.hatBeta i) / 4) ∧
    a.clock.allowance i ≤ Real.exp (-(Real.log (a.clock.hatBeta i))) := by
  let h := a.clock.hatBeta i
  have hp : 0 < h := zero_lt_one.trans_le hh
  have hy : 0 ≤ Real.log h := Real.log_nonneg hh
  have hs : (Real.sqrt h)⁻¹ = Real.exp (-(Real.log h / 2)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp, ← Real.exp_neg]
    congr 1
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [Calendar.threshold, Calendar.hatCoupling, Calendar.monitor, hs, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  · have hj : (1 : ℝ) ≤ a.clock.J i := by
      exact_mod_cast (show 1 ≤ a.clock.J i from (by decide : 1 ≤ 4).trans (a.clock.adm i))
    have ht := (a.fits.thetaRange i).2.trans (inv_le_one_of_one_le₀ hj)
    unfold Calendar.loopCap Calendar.monitor
    rw [← Real.exp_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    exact (mul_le_of_le_one_right (sq_nonneg _) ht).trans (by linarith)
  · rw [Calendar.allowance, Calendar.hatCoupling, hs, ← Real.exp_mul]
    exact Real.exp_le_exp.mpr (by linarith)

private theorem scale {n : ℕ} (h1 : T10_1.Stmt) {p : Sheet (G n)} {b : Side}
    (F : HS.PrefixFamily p b) {nn v i : ℕ} {u : Rep (G n) ((F.levels nn).S.side i v)}
    {w : Rep (G n) ((F.levels nn).S.side (i + 1) v)} (H : Coarse F nn v i u w)
    (h12 : 12 ≤ F.bar) (h3 : 3 * ((G n).slopeConstant * Real.log b.val) ≤ F.bar) :
    F.bar ≤ (F.levels nn).clock.hatBeta i ∧
    (F.levels nn).clock.hatBeta i / 4 ≤ u.beta ∧ u.beta ≤ 3 * (F.levels nn).clock.hatBeta i := by
  let d := (G n).slopeConstant * Real.log b.val
  have hd : 0 < d := by
    have hl := HS.step_pos (F.levels nn) i
    rw [F.block nn i H.lt] at hl
    exact mul_pos (Gauge.slopeConstant_pos (HS.SU.simple n)) hl
  have hbar : F.bar ≤ (F.levels nn).clock.hatBeta i := by
    change F.bar ≤ HS.H (F.levels nn) i
    rw [F.hat nn i H.lt.le]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hd.le)
  have he := HS.h_step (F.levels nn) i
  rw [F.block nn i H.lt] at he
  have hw := H.band
  change (F.levels nn).clock.hatBeta (i + 1) / 2 ≤ w.beta ∧
    w.beta ≤ 2 * (F.levels nn).clock.hatBeta (i + 1) at hw
  change (F.levels nn).clock.hatBeta (i + 1) = _ at he
  rw [he] at hw
  have hdr := H.relays.drift
  rw [F.block nn i H.lt] at hdr
  exact ⟨hbar, h1.1 _ _ _ _ hd (h12.trans hbar) (h3.trans hbar) hw.1 hw.2
    (hdr.trans (F.drift nn i H.lt))⟩

private theorem energy_le {n : ℕ} {s : Side} (h0d : T0d.Stmt) (u : Rep (G n) s)
    {σ C Λ δ w : ℝ} (H : u.Lawful σ C Λ δ w) (hβ : 0 ≤ u.beta)
    (U : Field (Torus s) (SU (n + 2))) {g : ℝ} (hg : 0 ≤ g)
    (hpos : 0 < u.activities.gas u.p (read U))
    (hgas : u.activities.gas u.p (read U) ≤ Real.exp ((flags u.p.threshold (read U)).card * g)) :
    u.beta * u.clip.linear / (Fintype.card Signed : ℝ) *
      (∑ q, min (absSU (hol U q) ^ 2) (u.p.threshold / 2 * absSU (hol U q))) -
      (u.beta * (C * u.p.threshold ^ 3 + C * u.p.threshold ^ 4) +
        Λ * u.p.threshold ^ 2 + δ + g) * (Fintype.card (Pt (Torus s)) : ℝ)
      ≤ repEnergy u 0 U - repEnergy u 0 1 := by
  have hc := channel_le u H.paths hβ (read U)
  simp_rw [chord_read h0d U] at hc
  have ha := additive_le H.labels.boundE (read U)
  have hl := Real.log_le_log hpos hgas
  rw [Real.log_exp] at hl
  have hcard : (flags u.p.threshold (read U)).card ≤ Fintype.card (Lattice.Site s) :=
    Finset.card_le_univ _
  have hlog : Real.log (u.activities.gas u.p (read U)) ≤
      (Fintype.card (Lattice.Site s) : ℝ) * g := hl.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hg)
  unfold repEnergy
  rw [show read (1 : Field (Torus s) (SU (n + 2))) = 1 from rfl, flat_eval u H.labels.regular,
    Real.log_exp, Rep.eval, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp, Rep.exponent]
  linarith only [hc, ha, hlog]

theorem proof (n : ℕ) (h0d : T0d.Stmt) (h1 : T10_1.Stmt) (h4 : T10_4a.Stmt n)
    (_hr : T10_4r.Stmt n) : T10_5b.Stmt n := by
  intro p hp b
  obtain ⟨B, hB⟩ := numerical_floor (p.profile p.first).paths
  obtain ⟨B₄, h₄⟩ := h4 p hp b
  let d := (G n).slopeConstant * Real.log b.val
  let c₀ := (p.profile p.first).clip.linear / (Fintype.card Signed : ℝ)
  let h₀ := max (max B B₄) (max 12 (3 * d))
  have hcard : (0 : ℝ) < Fintype.card Signed := by exact_mod_cast Fintype.card_pos (α := Signed)
  refine ⟨min c₀ (1 / 8), h₀, lt_min (div_pos (p.profile p.first).clip.tail_pos hcard) (by norm_num), ?_⟩
  intro c _ hcc F hF nn v i u w H U
  have hleft := (le_max_left (max B B₄) (max 12 (3 * d))).trans hF
  have hright := (le_max_right (max B B₄) (max 12 (3 * d))).trans hF
  have h12 := (le_max_left 12 (3 * d)).trans hright
  obtain ⟨hbar, hlow, hupp⟩ := scale h1 F H h12 ((le_max_right 12 (3 * d)).trans hright)
  let a := F.levels nn
  let h := a.clock.hatBeta i
  have hh : 1 ≤ h := (by norm_num : (1 : ℝ) ≤ 12).trans (h12.trans hbar)
  have hα : 1 ≤ u.beta := by linarith only [hlow, h12.trans hbar]
  have hpoint : u.p.threshold = a.clock.threshold i := congrArg BudgetPoint.threshold H.lives.point
  have hclip : u.clip = (p.profile p.first).clip := H.lives.clip.trans
    (congrArg Stage.clip (F.params nn i H.lt.le))
  have hcap : a.params i = p.profile p.first := F.params nn i H.lt.le
  obtain ⟨hm, hg, habs⟩ := hB h ((le_max_left B B₄).trans (hleft.trans hbar)) hh
  obtain ⟨ht, hΛ, hδ⟩ := calendar_bounds a i hh hm
  obtain ⟨hgpos, hgas⟩ := h₄ F ((le_max_right B B₄).trans hleft) nn v i u w H (read U)
  have he := energy_le h0d u H.lives.valid (zero_le_one.trans hα) U (Real.exp_pos _).le hgpos hgas
  have herr := error_le (p.profile p.first).paths_pos.le hh (zero_le_one.trans hα) hupp
    u.p.threshold_pos.le u.p.threshold_le (by simpa only [hpoint] using ht) hΛ hδ hg
  rw [hcap, hclip] at he
  have hpow : (6 * (p.profile p.first).paths + 4) * Real.exp (-(Real.log h) / 4) ≤ u.beta ^ (-c) := by
    calc
      _ ≤ Real.exp (Real.log h / 8 - Real.log 3 / 8) * Real.exp (-(Real.log h) / 4) :=
        mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
      _ = (3 * h) ^ (-(1 / 8) : ℝ) := by
        rw [← Real.exp_add, Real.rpow_def_of_pos (mul_pos (by norm_num) (zero_lt_one.trans_le hh) : 0 < 3 * h),
          Real.log_mul (by norm_num) (zero_lt_one.trans_le hh).ne']
        congr 1
        ring
      _ ≤ u.beta ^ (-(1 / 8) : ℝ) := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hα) hupp (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hα (neg_le_neg (hcc.trans (min_le_right ..)))
  have hsum : 0 ≤ ∑ q, min (absSU (hol U q) ^ 2) (u.p.threshold / 2 * absSU (hol U q)) := by
    apply Finset.sum_nonneg
    intro q _
    have hz : 0 ≤ absSU (hol U q) := by rw [← chord_read h0d U q]; exact (G n).chord_nonneg _
    exact le_min (sq_nonneg _) (mul_nonneg (half_pos u.p.threshold_pos).le hz)
  have hmain := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hcc.trans (min_le_left ..)) (zero_le_one.trans hα)) hsum
  have herror := mul_le_mul_of_nonneg_right (herr.trans hpow)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (Pt (Torus ((F.levels nn).S.side i v)))))
  dsimp only [c₀] at hmain
  exact (sub_le_sub (by convert hmain using 1; ring) herror).trans he

end Bridge.T10_5b
