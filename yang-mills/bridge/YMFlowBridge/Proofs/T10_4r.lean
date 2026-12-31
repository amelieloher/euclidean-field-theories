import YMFlowBridge.Statements.Admissible
import YM.RG.ActivityBounds
import Simple

/-! # Proof of T10.4r -/

namespace Bridge.T10_4r

open YM YM.Lattice YM.RG YM.Wilson YMFlow
open scoped BigOperators

private theorem cutoff_summable {Gg : Gauge} {s : Side} {p : BudgetPoint}
    {A : Activities Gg s} {δ w : ℝ} (h : A.Valid p δ w) (U : Config Gg s) :
    Summable (fun k => ETerm A p.threshold k U) := by
  classical
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((Activities.ESeries h).absolute U))
  intro k
  by_cases hh : Healthy p.threshold (A.reg k).support U
  · rw [Activities.regularOccurrence, masked_eq _ _ _ _ hh, ETerm, norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    rw [norm_prod]
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (chi_mem _).1]
      exact (chi_mem _).2
  · simp only [Healthy, Finset.disjoint_left, not_forall, not_not] at hh
    obtain ⟨x, hx, hf⟩ := hh
    obtain ⟨q, hq, ht⟩ := (flags_spec p.threshold U x).mp hf
    have hm : q ∈ Finset.univ.filter (fun q : Face (Per s) =>
        ¬ Disjoint (touched q) (A.reg k).support) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hd => Finset.disjoint_left.mp hd hq hx⟩
    have hz : chi (Gg.chord (faceValue U q) ^ 2 / p.threshold ^ 2) = 0 := by
      apply chi_of_ge
      rw [le_div_iff₀ (sq_pos_of_pos p.threshold_pos)]
      nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < Gg.chord (faceValue U q) + p.threshold by linarith [p.threshold_pos]),
        sq_nonneg p.threshold]
    rw [ETerm, Finset.prod_eq_zero hm hz, mul_zero, norm_zero]
    exact norm_nonneg _

private theorem energy_identity {n : ℕ} {s : Side} (u : Rep (G n) s)
    (U : Field (Torus s) (SU (n + 2))) (hp : 0 < u.eval (read U))
    (hE : Summable (fun k => u.activities.regularOccurrence u.p k (read U)))
    (hC : Summable (fun k => ETerm u.activities u.p.threshold k (read U)))
    (hW : u.beta * Wtorus u.path u.clip u.beta (read U) =
      (Fintype.card Signed : ℝ)⁻¹ *
        ∑ t : Signed, principalRaw u.path u.clip u.beta (pull t 0 (read U))) :
    repEnergy u 0 U - repS u U =
      -(u.v * (Fintype.card (Lattice.Site s) : ℝ)) +
        (Fintype.card Signed : ℝ)⁻¹ * ∑ t : Signed,
          (u.path.principal u.clip u.p u.beta (pull t 0 (read U)) -
            principalRaw u.path u.clip u.beta (pull t 0 (read U))) +
        ∑' k, (u.activities.regularOccurrence u.p k (read U) -
          ETerm u.activities u.p.threshold k (read U)) -
        Real.log (u.activities.gas u.p (read U)) := by
  classical
  have hg := pos_of_mul_pos_right hp (Real.exp_pos _).le
  have hf : (∑ X, ECore u.activities u.p.threshold X U) =
      ∑' k, ETerm u.activities u.p.threshold k (read U) := by
    simp only [ECore, EX]
    have h := (hC.hasSum.tsum_fiberwise (fun k => enlarge (u.activities.reg k).support)).tsum_eq
    rw [tsum_fintype] at h
    rw [← h]
    congr 1

  rw [repEnergy, repS, hW, hf, Rep.eval, Real.log_mul (Real.exp_ne_zero _) hg.ne',
    Real.log_exp, Rep.exponent, Activities.additive, PathData.inChannels,
    Finset.sum_sub_distrib, hE.tsum_sub hC]
  ring

private theorem finite_prod_summable {I J : Type} [Fintype I] {f : I × J → ℝ}
    (h : ∀ i, Summable (fun j => ‖f (i, j)‖)) :
    Summable (fun z => ‖f z‖) :=
  (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨h, Summable.of_finite⟩

private theorem pair_sum {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (a : ℕ → E) (h : Summable fun i => ‖a i‖) :
    (Summable fun ij : ℕ × ℕ => ‖inner ℝ (a ij.1) (a ij.2)‖) ∧
      (∑' ij : ℕ × ℕ, inner ℝ (a ij.1) (a ij.2)) = ‖∑' i, a i‖ ^ 2 := by
  have hh : Summable fun i : ℕ × ℕ => ‖inner ℝ (a i.1) (a i.2)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun _ => norm_inner_le_norm _ _) (h.mul_of_nonneg h (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
  refine ⟨hh, ?_⟩
  have hf (i : ℕ) : Summable fun j => inner ℝ (a i) (a j) :=
    h.of_norm.map (innerSL ℝ (a i)) (innerSL ℝ (a i)).continuous
  rw [hh.of_norm.tsum_prod' hf]
  trans ∑' i, inner ℝ (a i) (∑' j, a j)
  · exact tsum_congr fun i => ((innerSL ℝ (a i)).map_tsum h.of_norm).symm
  simp_rw [real_inner_comm (∑' j, a j)]
  exact ((innerSL ℝ (∑' j, a j)).map_tsum h.of_norm).symm.trans
    (real_inner_self_eq_norm_sq _)

private theorem atom_summable {Gg : Gauge} {s : Side} {k : ℕ} (a : ℕ → Atom Gg k)
    {σ C : ℝ} (hσ : 0 < σ) (h : SumBudget (fun i => (a i).budget σ) C)
    (U : Config Gg s) (x : Lattice.Site s) :
    Summable (fun i => ‖(a i).unmasked U x‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => by
    rw [Real.norm_eq_abs]
    exact ((a i).unmasked_bound U x).trans
      (mul_le_mul_of_nonneg_right ((a i).lower_budget σ hσ) (by positivity)))
    (h.2.1.mul_right _)

private def kindEquiv :
    PlaqAxes ⊕ ((PlaqAxes × (ℕ × ℕ)) ⊕ (ℕ ⊕ (ℕ ⊕ ℕ))) ≃ WKind where
  toFun
    | .inl q => .plaq q
    | .inr (.inl (q, i, j)) => .row q i j
    | .inr (.inr (.inl k)) => .cubic k
    | .inr (.inr (.inr (.inl k))) => .quartic k
    | .inr (.inr (.inr (.inr k))) => .loop k
  invFun
    | .plaq q => .inl q
    | .row q i j => .inr (.inl (q, i, j))
    | .cubic k => .inr (.inr (.inl k))
    | .quartic k => .inr (.inr (.inr (.inl k)))
    | .loop k => .inr (.inr (.inr (.inr k)))
  left_inv := by
    rintro (q | (⟨q, i, j⟩ | (k | (k | k)))) <;> rfl
  right_inv := by intro k; cases k <;> rfl

private theorem sum_elim {I J : Type} {f : I → ℝ} {g : J → ℝ}
    (hf : Summable f) (hg : Summable g) :
    Summable (Sum.elim f g) ∧
      (∑' z, Sum.elim f g z) = (∑' i, f i) + ∑' j, g j :=
  ⟨Summable.sum _ hf hg, Summable.tsum_sum hf hg⟩

private theorem kind_sum (f : WKind → ℝ)
    (hp : Summable fun q => f (.plaq q))
    (hr : Summable fun z : PlaqAxes × (ℕ × ℕ) => f (.row z.1 z.2.1 z.2.2))
    (hc : Summable fun k => f (.cubic k)) (hq : Summable fun k => f (.quartic k))
    (hl : Summable fun k => f (.loop k)) :
    Summable f ∧ (∑' k, f k) =
      (∑' q, f (.plaq q)) + (∑' z : PlaqAxes × (ℕ × ℕ), f (.row z.1 z.2.1 z.2.2)) +
      (∑' k, f (.cubic k)) + (∑' k, f (.quartic k)) + (∑' k, f (.loop k)) := by
  let g := Sum.elim (fun q => f (.plaq q))
    (Sum.elim (fun z : PlaqAxes × (ℕ × ℕ) => f (.row z.1 z.2.1 z.2.2))
      (Sum.elim (fun k => f (.cubic k))
        (Sum.elim (fun k => f (.quartic k)) (fun k => f (.loop k)))))
  have hg : f ∘ kindEquiv = g := by
    funext z
    rcases z with (q | (⟨q, i, j⟩ | (k | (k | k)))) <;> rfl
  have h1 := sum_elim hq hl
  have h2 := sum_elim hc h1.1
  have h3 := sum_elim hr h2.1
  have h4 := sum_elim hp h3.1
  refine ⟨kindEquiv.summable_iff.mp (hg ▸ h4.1), ?_⟩
  rw [← kindEquiv.tsum_eq f]
  change (∑' z, (f ∘ kindEquiv) z) = _
  rw [hg]
  rw [show (∑' z, g z) = _ from h4.2, h3.2, h2.2, h1.2]
  abel

private noncomputable def base {Gg : Gauge} (R : PathData Gg) (c : Clip) (V : CoverConfig Gg) : ℝ :=
  ∑ q : PlaqAxes, (c.direct * Gg.chord (faceValue V (0, q)) ^ 2 / 2 +
    ‖∑' i, (R.row q i).1 • (R.row q i).2.eval V‖ ^ 2 / 2)

private noncomputable def atoms {Gg : Gauge} {k : ℕ} (a : ℕ → Atom Gg k) (V : CoverConfig Gg) : ℝ :=
  ∑' i, (a i).poly fun j => ((a i).leg j).eval V

private theorem channel_sum {Gg : Gauge} {s : Side} {R : PathData Gg} {c : Clip}
    {σ C Λ β : ℝ} (h : R.Bounds c σ C Λ) (U : Config Gg s) (x : Lattice.Site s)
    (t : Signed) :
    Summable (fun k => ‖wTerm R c β (t, k) (expandAt x U)‖) ∧
    (∑' k, wTerm R c β (t, k) (expandAt x U)) =
      (Fintype.card Signed : ℝ)⁻¹ *
        (base R c (pull t 0 (expandAt x U)) + atoms R.cubic (pull t 0 (expandAt x U)) +
          atoms R.quartic (pull t 0 (expandAt x U)) + β⁻¹ * atoms R.loop (pull t 0 (expandAt x U))) := by
  classical
  let V := expandAt x U
  let f (t : Signed) (k : WKind) := wTerm R c β (t, k) V
  change Summable (fun k => ‖f t k‖) ∧ _
  let y := (t.actEquiv (R := Per s)).symm x
  let U' := pull t 0 U
  have hv : expandAt y U' = pull t 0 V := by
    rw [expandAt_pull]
    simp only [affine, add_zero, V]
    exact congrArg (fun z => pull t 0 (expandAt z U))
      ((t.actEquiv (R := Per s)).apply_symm_apply x)
  let a (q : PlaqAxes) (i : ℕ) := R.ellTerms (y, q) i U'
  have ha (q : PlaqAxes) : Summable fun i => ‖a q i‖ := (R.ell_dominated h (y, q)).absolute U'
  have hr (q : PlaqAxes) := pair_sum (a q) (ha q)
  let d := (Fintype.card Signed : ℝ)⁻¹
  have he (q : PlaqAxes) (i j : ℕ) :
      f t (.row q i j) = (d / 2) * inner ℝ (a q i) (a q j) := by
    simp only [f, V, wTerm, d, a, PathData.ellTerms, Slot.atSite, hv,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have hrow (q : PlaqAxes) : Summable fun ij : ℕ × ℕ => ‖f t (.row q ij.1 ij.2)‖ := by
    simpa only [he, norm_mul] using (hr q).1.mul_left ‖d / 2‖
  have hrows := finite_prod_summable (f := fun z : PlaqAxes × (ℕ × ℕ) =>
    f t (.row z.1 z.2.1 z.2.2)) hrow
  have h3 := atom_summable R.cubic h.width h.three U' y
  have h4 := atom_summable R.quartic h.width h.four U' y
  have h2 := atom_summable R.loop h.width h.two U' y
  simp only [Atom.unmasked, Slot.atSite, hv] at h3 h4 h2
  have hc : Summable (fun k => ‖f t (.cubic k)‖) := by
    simpa only [f, wTerm, norm_mul] using h3.mul_left ‖d‖
  have hq : Summable (fun k => ‖f t (.quartic k)‖) := by
    simpa only [f, wTerm, norm_mul] using h4.mul_left ‖d‖
  have hl : Summable (fun k => ‖f t (.loop k)‖) := by
    simpa only [f, wTerm, norm_mul] using h2.mul_left ‖d * β⁻¹‖
  have hp : Summable (fun q : PlaqAxes => ‖f t (.plaq q)‖) := Summable.of_finite
  refine ⟨(kind_sum (fun k => ‖f t k‖) hp hrows hc hq hl).1, ?_⟩
  rw [(kind_sum (f t) hp.of_norm hrows.of_norm hc.of_norm hq.of_norm hl.of_norm).2]
  have hrs : (∑' z : PlaqAxes × (ℕ × ℕ), f t (.row z.1 z.2.1 z.2.2)) =
      ∑ q, d * (‖∑' i, a q i‖ ^ 2 / 2) := by
    rw [hrows.of_norm.tsum_prod' (fun q => (hrow q).of_norm), tsum_fintype]
    apply Finset.sum_congr rfl
    intro q _
    simp_rw [he, tsum_mul_left, (hr q).2]
    ring
  rw [hrs]
  simp only [f, wTerm, tsum_fintype, tsum_mul_left]
  have haeq (q : PlaqAxes) (i : ℕ) :
      a q i = (R.row q i).1 • (R.row q i).2.eval (pull t 0 V) := by
    simp only [a, PathData.ellTerms, Slot.atSite, hv]
  simp only [base, atoms, haeq, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  ring

private theorem site_sum {Gg : Gauge} {s : Side} {R : PathData Gg} {c : Clip}
    {σ C Λ β : ℝ} (h : R.Bounds c σ C Λ) (U : Config Gg s) (x : Lattice.Site s) :
    wSite R c β (expandAt x U) =
      ∑ t : Signed, (Fintype.card Signed : ℝ)⁻¹ *
        (base R c (pull t 0 (expandAt x U)) + atoms R.cubic (pull t 0 (expandAt x U)) +
          atoms R.quartic (pull t 0 (expandAt x U)) + β⁻¹ * atoms R.loop (pull t 0 (expandAt x U))) := by
  classical
  let f (z : Signed × WKind) := wTerm R c β z (expandAt x U)
  have hc (t : Signed) := channel_sum (β := β) h U x t
  have hf := finite_prod_summable (f := f) fun t => (hc t).1
  change (∑' z, f z) = _
  rw [hf.of_norm.tsum_prod' (fun t => (hc t).1.of_norm), tsum_fintype]
  exact Finset.sum_congr rfl fun t _ => (hc t).2

private theorem raw_sites {Gg : Gauge} {s : Side} (R : PathData Gg) (c : Clip)
    (β : ℝ) (U : Config Gg s) :
    principalRaw R c β U = ∑ x : Lattice.Site s,
      (β * (base R c (expandAt x U) + atoms R.cubic (expandAt x U) +
        atoms R.quartic (expandAt x U)) + atoms R.loop (expandAt x U)) := by
  classical
  have hf (x : Lattice.Site s) (q : PlaqAxes) :
      faceValue (expandAt x U) (0, q) = faceValue U (x, q) := by
    simp [faceValue, travel_at]
  simp only [principalRaw, Fintype.sum_prod_type, base, hf, atoms, PathData.ell,
    PathData.ellTerms, Atom.unmasked, Slot.atSite, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  abel

private theorem raw_average {Gg : Gauge} {s : Side} {R : PathData Gg} {c : Clip}
    {σ C Λ β : ℝ} (h : R.Bounds c σ C Λ) (hb : β ≠ 0) (U : Config Gg s) :
    β * Wtorus R c β U = (Fintype.card Signed : ℝ)⁻¹ *
      ∑ t : Signed, principalRaw R c β (pull t 0 U) := by
  classical
  unfold Wtorus
  simp_rw [site_sum h]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [raw_sites]
  conv_rhs => rw [Finset.mul_sum]
  conv_lhs => rw [← (t.actEquiv (R := Per s)).toEquiv.sum_comp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have hx : pull t 0 (expandAt (t.act x) U) = expandAt x (pull t 0 U) := by
    rw [expandAt_pull, affine, add_zero]
  change β * ((Fintype.card Signed : ℝ)⁻¹ *
    (base R c (pull t 0 (expandAt (t.act x) U)) +
      atoms R.cubic (pull t 0 (expandAt (t.act x) U)) +
      atoms R.quartic (pull t 0 (expandAt (t.act x) U)) +
      β⁻¹ * atoms R.loop (pull t 0 (expandAt (t.act x) U)))) = _
  rw [hx, mul_left_comm β, mul_add β, ← mul_assoc β β⁻¹, mul_inv_cancel₀ hb, one_mul]

theorem proof (n : ℕ) : T10_4r.Stmt n := by
  intro p _ b
  let d := (G n).slopeConstant * Real.log b.val
  refine ⟨3 * d + 1, ?_⟩
  intro F hbar nn v i u w h U
  have hi : i + 1 ≤ nn := h.lt
  have hlog := HS.step_pos (F.levels nn) i
  rw [F.block nn i h.lt] at hlog
  have hd : 0 ≤ d := mul_nonneg (Gauge.slopeConstant_pos (HS.SU.simple n)).le hlog.le
  have hh : HS.H (F.levels nn) (i + 1) / 2 ≤ w.beta := h.band.1
  rw [F.hat nn (i + 1) hi] at hh
  have hdr := h.relays.drift
  rw [F.block nn i h.lt] at hdr
  have hu := (abs_le.mp hdr).2
  have hsmall := F.drift nn i h.lt
  have hnonneg : 0 ≤ ((i + 1 : ℕ) : ℝ) * d := mul_nonneg (by positivity) hd
  change 3 * d + 1 ≤ F.bar at hbar
  change (F.bar + ((i + 1 : ℕ) : ℝ) * d) / 2 ≤ w.beta at hh
  change w.beta - u.beta - d ≤ _ at hu
  change _ ≤ d / 4 at hsmall
  have hβ : 0 < u.beta := by linarith
  have hW := raw_average h.lives.valid.paths hβ.ne' (read U)
  have hE := (Activities.ESeries h.lives.valid.labels).summable (read U)
  have hC := cutoff_summable h.lives.valid.labels (read U)
  exact ⟨hW, hE, hC, energy_identity u U (h.pos _) hE hC hW⟩

end Bridge.T10_4r
